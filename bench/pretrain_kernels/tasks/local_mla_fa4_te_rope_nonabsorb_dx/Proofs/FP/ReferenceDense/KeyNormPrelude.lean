import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (model sum_real sum_fp32 bf fp read_fp read_bf)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (sum_bf16)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace Stage560

def code (rows : Nat) : ComputeKernel :=
  let vmm_6_ptr : RegionName := "vmm_6"
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  triton {
    r107_z = tl.arange($(rows))
    r107_value = tl.load($(vmm_6_ptr) + ((((r107_z / $(32768)) % $(2)) * $(32768)) + (((r107_z / $(256)) % $(128)) * $(256)) + (r107_z % $(256))), dtype=tl.bfloat16)
    r107_value = r107_value.to(tl.float32)
    r107_value = tl.broadcast_to(r107_value, [$(rows)])
    tl.store($(vto_copy_28_ptr) + r107_z, r107_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "vmm_6") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vto_copy_28") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 560).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 560).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmm_6" 0 = bf (FP.Value.qNaN .bf16)) :
    (evaluate rest rows s).val.mem "vto_copy_28" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_28" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_bf]

  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmm_6" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 560).take 5) s t ∧ t.mem "vto_copy_28" 0 = fp nan32 := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 65536 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage560

namespace Stage565

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_28_ptr : RegionName := "vto_copy_28"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vmul_35_ptr : RegionName := "vmul_35"
  triton {
    r108_z = tl.arange($(rows))
    r108_value = (tl.load($(vto_copy_28_ptr) + ((((r108_z / $(32768)) % $(2)) * $(32768)) + (((r108_z / $(256)) % $(128)) * $(256)) + (r108_z % $(256))), dtype=tl.float32) * tl.cast(tl.load($(vto_copy_4_ptr) + (r108_z % $(256)), dtype=tl.bfloat16), tl.float32))
    r108_value = r108_value.to(tl.float32)
    r108_value = tl.broadcast_to(r108_value, [$(rows)])
    tl.store($(vmul_35_ptr) + r108_z, r108_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "vto_copy_28") (read1 : 256 ≤ b "vto_copy_4") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_35") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 565).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 565).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vto_copy_28" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vmul_35" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vmul_35" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change fp (FP.mul .ieeeValue nan32 _) = fp nan32
  exact congrArg fp (product_left _)
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vto_copy_28" 0 = fp nan32) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 565).take 5) s t ∧ t.mem "vmul_35" 0 = fp nan32 := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 65536 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage565

namespace Stage570

def code (rows : Nat) : ComputeKernel :=
  let vmul_35_ptr : RegionName := "vmul_35"
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vmul_36_ptr : RegionName := "vmul_36"
  triton {
    r109_z = tl.arange($(rows))
    r109_value = (tl.load($(vmul_35_ptr) + ((((r109_z / $(32768)) % $(2)) * $(32768)) + (((r109_z / $(256)) % $(128)) * $(256)) + (r109_z % $(256))), dtype=tl.float32) * tl.load($(vto_copy_22_ptr) + ((((r109_z / $(32768)) % $(2)) * $(32768)) + (((r109_z / $(256)) % $(128)) * $(256)) + (r109_z % $(256))), dtype=tl.float32))
    r109_value = r109_value.to(tl.float32)
    r109_value = tl.broadcast_to(r109_value, [$(rows)])
    tl.store($(vmul_36_ptr) + r109_z, r109_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "vmul_35") (read1 : 65536 ≤ b "vto_copy_22") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_36") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 570).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 570).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage570

namespace Stage575

def code (rows : Nat) : ComputeKernel :=
  let vmul_35_ptr : RegionName := "vmul_35"
  let vrsqrt_1_ptr : RegionName := "vrsqrt_1"
  let vmul_37_ptr : RegionName := "vmul_37"
  triton {
    r110_z = tl.arange($(rows))
    r110_value = (tl.load($(vmul_35_ptr) + ((((r110_z / $(32768)) % $(2)) * $(32768)) + (((r110_z / $(256)) % $(128)) * $(256)) + (r110_z % $(256))), dtype=tl.float32) * tl.load($(vrsqrt_1_ptr) + ((((r110_z / $(32768)) % $(2)) * $(128)) + ((r110_z / $(256)) % $(128))), dtype=tl.float32))
    r110_value = r110_value.to(tl.float32)
    r110_value = tl.broadcast_to(r110_value, [$(rows)])
    tl.store($(vmul_37_ptr) + r110_z, r110_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "vmul_35") (read1 : 256 ≤ b "vrsqrt_1") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vmul_37") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 575).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 575).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmul_35" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vmul_37" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vmul_37" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change fp (FP.mul .ieeeValue nan32 _) = fp nan32
  exact congrArg fp (product_left _)
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmul_35" 0 = fp nan32) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 575).take 5) s t ∧ t.mem "vmul_37" 0 = fp nan32 := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 65536 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage575

namespace Stage580

def code (rows : Nat) : ComputeKernel :=
  let vmul_36_ptr : RegionName := "vmul_36"
  let vsum_2_ptr : RegionName := "vsum_2"
  triton {
    r111_z = tl.arange($(rows))
    r111_lane = tl.arange($(256))
    r111_value = tl.sum(tl.load($(vmul_36_ptr) + ((((r111_z[:, None] / $(128)) % $(2)) * $(32768)) + ((r111_z[:, None] % $(128)) * $(256)) + r111_lane[None, :]), dtype=tl.float32), axis=1)
    r111_value = r111_value.to(tl.float32)
    r111_value = tl.broadcast_to(r111_value, [$(rows)])
    tl.store($(vsum_2_ptr) + r111_z, r111_value)
  }

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16]
  try rfl

private theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (read0 : 65536 ≤ b "vmul_36") (rowsFit : rows ≤ 256) (write : rows ≤ b "vsum_2") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_real, sum_fp32, sum_bf16, Safety.traceSafeList, Safety.stepSafe,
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
    (code 256).surfaceBody = (Kernels.original.surfaceBody.drop 580).take 6 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 580).take 6) s t := by
  let t := evaluate rest 256 s
  have ran : Trace (model rest) BufferBounds.bounds (code 256).surfaceBody s t.val :=
    ⟨t.property, safe rest 256 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage580

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceDense
