import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem mul_nan32 (other : FP.Value .fp32) : FP.mul .ieeeValue nan32 other = nan32 := by
  exact product_left other

namespace Stage491

def code (rows : Nat) : ComputeKernel :=
  let vmm_6_ptr : RegionName := "vmm_6"
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  triton {
    r93_z = tl.arange($(rows))
    r93_value = tl.load($(vmm_6_ptr) + ((((r93_z / $(65536)) % $(2)) * $(65536)) + (((r93_z / $(512)) % $(128)) * $(512)) + (r93_z % $(512))), dtype=tl.bfloat16)
    r93_value = r93_value.to(tl.float32)
    r93_value = tl.broadcast_to(r93_value, [$(rows)])
    tl.store($(vto_copy_24_ptr) + r93_z, r93_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vmm_6") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vto_copy_24") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 491).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 491).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmm_6" 0 = bf (FP.Value.qNaN .bf16)) :
    (evaluate rest rows s).val.mem "vto_copy_24" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_24" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_bf]

  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmm_6" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 491).take 5) s t ∧ t.mem "vto_copy_24" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 131072 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage491

namespace Stage496

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_24_ptr : RegionName := "vto_copy_24"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vmul_29_ptr : RegionName := "vmul_29"
  triton {
    r94_z = tl.arange($(rows))
    r94_value = (tl.load($(vto_copy_24_ptr) + ((((r94_z / $(65536)) % $(2)) * $(65536)) + (((r94_z / $(512)) % $(128)) * $(512)) + (r94_z % $(512))), dtype=tl.float32) * tl.cast(tl.load($(vto_copy_4_ptr) + (r94_z % $(512)), dtype=tl.bfloat16), tl.float32))
    r94_value = r94_value.to(tl.float32)
    r94_value = tl.broadcast_to(r94_value, [$(rows)])
    tl.store($(vmul_29_ptr) + r94_z, r94_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vto_copy_24") (read1 : 512 ≤ b "vto_copy_4") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vmul_29") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 496).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 496).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vto_copy_24" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vmul_29" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vmul_29" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change Cell.mk .real ((arithmetic rest).cast (some .fp32) .real .real
    (FP.PermutePair.store32 (FP.mul .ieeeValue nan32
      ((arithmetic rest).cast (some .fp32) .bf16 .real ((s.mem "vto_copy_4" 0).read .bf16)).f32))) = _
  rw [mul_nan32]
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vto_copy_24" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 496).take 5) s t ∧ t.mem "vmul_29" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 131072 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage496

namespace Stage501

def code (rows : Nat) : ComputeKernel :=
  let vmul_29_ptr : RegionName := "vmul_29"
  let vto_copy_18_ptr : RegionName := "vto_copy_18"
  let vmul_30_ptr : RegionName := "vmul_30"
  triton {
    r95_z = tl.arange($(rows))
    r95_value = (tl.load($(vmul_29_ptr) + ((((r95_z / $(65536)) % $(2)) * $(65536)) + (((r95_z / $(512)) % $(128)) * $(512)) + (r95_z % $(512))), dtype=tl.float32) * tl.load($(vto_copy_18_ptr) + ((((r95_z / $(65536)) % $(2)) * $(65536)) + (((r95_z / $(512)) % $(128)) * $(512)) + (r95_z % $(512))), dtype=tl.float32))
    r95_value = r95_value.to(tl.float32)
    r95_value = tl.broadcast_to(r95_value, [$(rows)])
    tl.store($(vmul_30_ptr) + r95_z, r95_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vmul_29") (read1 : 131072 ≤ b "vto_copy_18") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vmul_30") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 501).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 501).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage501

namespace Stage506

def code (rows : Nat) : ComputeKernel :=
  let vmul_29_ptr : RegionName := "vmul_29"
  let vrsqrt_1_ptr : RegionName := "vrsqrt_1"
  let vmul_31_ptr : RegionName := "vmul_31"
  triton {
    r96_z = tl.arange($(rows))
    r96_value = (tl.load($(vmul_29_ptr) + ((((r96_z / $(65536)) % $(2)) * $(65536)) + (((r96_z / $(512)) % $(128)) * $(512)) + (r96_z % $(512))), dtype=tl.float32) * tl.load($(vrsqrt_1_ptr) + ((((r96_z / $(65536)) % $(2)) * $(128)) + ((r96_z / $(512)) % $(128))), dtype=tl.float32))
    r96_value = r96_value.to(tl.float32)
    r96_value = tl.broadcast_to(r96_value, [$(rows)])
    tl.store($(vmul_31_ptr) + r96_z, r96_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 131072 ≤ b "vmul_29") (read1 : 256 ≤ b "vrsqrt_1") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vmul_31") :
    Safety.traceSafeList (arithmetic rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, arithmetic, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact i.isLt.trans_le write
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ read1
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

private theorem source :
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 506).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 506).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmul_29" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vmul_31" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vmul_31" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change Cell.mk .real ((arithmetic rest).cast (some .fp32) .real .real
    (FP.PermutePair.store32 (FP.mul .ieeeValue nan32
      ((s.mem "vrsqrt_1" 0).read .real).f32))) = _
  rw [mul_nan32]
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmul_29" 0 = fp nan32) :
    ∃ t, Trace (arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 506).take 5) s t ∧ t.mem "vmul_31" 0 = fp nan32 := by
  let t := evaluate rest 131072 s
  have ran : Trace (arithmetic rest) WitnessInput.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s WitnessInput.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 131072 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage506

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceDense
