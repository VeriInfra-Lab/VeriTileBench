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
open VeriTile.Triton.FP.NonAbsorbWideScore (model canonical_fp32_load sum_real sum_fp32 bf fp read_fp read_bf)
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

namespace Stage621

def code (rows : Nat) : ComputeKernel :=
  let vmul_37_ptr : RegionName := "vmul_37"
  let vmul_41_ptr : RegionName := "vmul_41"
  let vadd_13_ptr : RegionName := "vadd_13"
  triton {
    r119_z = tl.arange($(rows))
    r119_value = (tl.load($(vmul_37_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(256)) % $(128)) * $(256)) + (r119_z % $(256))), dtype=tl.float32) + tl.load($(vmul_41_ptr) + ((((r119_z / $(32768)) % $(2)) * $(32768)) + (((r119_z / $(256)) % $(128)) * $(256)) + (r119_z % $(256))), dtype=tl.float32))
    r119_value = r119_value.to(tl.float32)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(vadd_13_ptr) + r119_z, r119_value)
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
    (read0 : 65536 ≤ b "vmul_37") (read1 : 65536 ≤ b "vmul_41") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vadd_13") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 621).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 621).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute

private theorem add_nan32 (other : FP.Value .fp32) : FP.add .ieeeValue nan32 other = nan32 := by
  unfold FP.add
  cases (FP.prepare .ieeeValue other).decode <;> rfl
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vmul_37" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vadd_13" 0 = fp nan32 := by
  simp only [evaluate]
  rw [dense_at rows "vadd_13" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp]
  change fp (FP.add .ieeeValue nan32 _) = fp nan32
  exact congrArg fp (add_nan32 _)
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmul_37" 0 = fp nan32) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 621).take 5) s t ∧ t.mem "vadd_13" 0 = fp nan32 := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 65536 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage621

namespace Stage626

def code (rows : Nat) : ComputeKernel :=
  let vadd_13_ptr : RegionName := "vadd_13"
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  triton {
    r120_z = tl.arange($(rows))
    r120_value = tl.load($(vadd_13_ptr) + ((((r120_z / $(32768)) % $(2)) * $(32768)) + (((r120_z / $(256)) % $(128)) * $(256)) + (r120_z % $(256))), dtype=tl.float32)
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(rows)])
    tl.store($(vto_copy_29_ptr) + r120_z, r120_value)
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
    (read0 : 65536 ≤ b "vadd_13") (rowsFit : rows ≤ 65536) (write : rows ≤ b "vto_copy_29") :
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
    (code 65536).surfaceBody = (Kernels.original.surfaceBody.drop 626).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 626).take 5) s t := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vadd_13" 0 = fp nan32) :
    (evaluate rest rows s).val.mem "vto_copy_29" 0 = bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_29" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_fp, canonical_fp32_load]
  change bf (FP.cast .bf16 .ieeeValue nan32) = bf (FP.Value.qNaN .bf16)
  exact congrArg bf (by decide +kernel)

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vadd_13" 0 = fp nan32) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 626).take 5) s t ∧ t.mem "vto_copy_29" 0 = bf (FP.Value.qNaN .bf16) := by
  let t := evaluate rest 65536 s
  have ran : Trace (model rest) BufferBounds.bounds (code 65536).surfaceBody s t.val :=
    ⟨t.property, safe rest 65536 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 65536 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage626

namespace Stage631

def code (rows : Nat) : ComputeKernel :=
  let vto_copy_29_ptr : RegionName := "vto_copy_29"
  let vadd_11_ptr : RegionName := "vadd_11"
  let vcat_8_ptr : RegionName := "vcat_8"
  triton {
    r121_z = tl.arange($(rows))
    r121_value = tl.where((r121_z % $(320)) < $(256), tl.load($(vto_copy_29_ptr) + ((((r121_z / $(40960)) % $(2)) * $(32768)) + (((r121_z / $(320)) % $(128)) * $(256)) + (((r121_z % $(320)) - $(0)) % $(256))), dtype=tl.bfloat16), tl.load($(vadd_11_ptr) + ((((((((r121_z / $(40960)) % $(2)) * $(8192)) + (((r121_z / $(320)) % $(128)) * $(64)) + ((r121_z % $(320)) - $(256))) / $(8192)) % $(2)) * $(8192)) + (((((((r121_z / $(40960)) % $(2)) * $(8192)) + (((r121_z / $(320)) % $(128)) * $(64)) + ((r121_z % $(320)) - $(256))) / $(64)) % $(128)) * $(64)) + (((((r121_z / $(40960)) % $(2)) * $(8192)) + (((r121_z / $(320)) % $(128)) * $(64)) + ((r121_z % $(320)) - $(256))) % $(64))), dtype=tl.bfloat16))
    r121_value = r121_value.to(tl.bfloat16)
    r121_value = tl.broadcast_to(r121_value, [$(rows)])
    tl.store($(vcat_8_ptr) + r121_z, r121_value)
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
    (read0 : 65536 ≤ b "vto_copy_29") (read1 : 16384 ≤ b "vadd_11") (rowsFit : rows ≤ 81920) (write : rows ≤ b "vcat_8") :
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
    (code 81920).surfaceBody = (Kernels.original.surfaceBody.drop 631).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 631).take 5) s t := by
  let t := evaluate rest 81920 s
  have ran : Trace (model rest) BufferBounds.bounds (code 81920).surfaceBody s t.val :=
    ⟨t.property, safe rest 81920 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
 
private theorem at_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (live : 0 < rows)
    (incoming : s.mem "vto_copy_29" 0 = bf (FP.Value.qNaN .bf16)) :
    (evaluate rest rows s).val.mem "vcat_8" 0 = bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at rows "vcat_8" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, integralMod,
    integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat, Fin.val_mk]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_sub]
  try simp only [if_pos (by decide : (0 : Nat) < 128), if_pos (by decide : (0 : Nat) < 256), if_pos (by decide : (0 : Nat) < 192), if_pos (by decide : (0 : Nat) < 512)]
  try dsimp only
  rw [incoming, read_bf]

  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vto_copy_29" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 631).take 5) s t ∧ t.mem "vcat_8" 0 = bf (FP.Value.qNaN .bf16) := by
  let t := evaluate rest 81920 s
  have ran : Trace (model rest) BufferBounds.bounds (code 81920).surfaceBody s t.val :=
    ⟨t.property, safe rest 81920 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source, at_zero rest 81920 s (by decide) incoming⟩

#axiomsClean execute_nan
end Stage631

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceDense
