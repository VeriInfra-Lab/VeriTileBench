import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.SelectionStage
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceDense

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
open local_mla_fa4_hd256_absorb_sink_wgrad.IndexedSelection (Plan)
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

namespace Stage512

def code (rows : Nat) : ComputeKernel :=
  let vadd_7_ptr : RegionName := "vadd_7"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r98_z = tl.arange($(rows))
    r98_value = tl.where((((r98_z % $(64)) >= $(1)) & ((r98_z % $(64)) < $(64)) & (((r98_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(vadd_7_ptr) + ((((r98_z / $(8192)) % $(2)) * $(4096)) + (((r98_z / $(64)) % $(128)) * $(32)) + ((((r98_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r98_value = r98_value.to(tl.bfloat16)
    r98_value = tl.broadcast_to(r98_value, [$(rows)])
    tl.store($(vslice_backward_ptr) + r98_z, r98_value)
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
    (read0 : 8192 ≤ b "vadd_7") (rowsFit : rows ≤ 16384) (write : rows ≤ b "vslice_backward") :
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
    (code 16384).surfaceBody = (Kernels.original.surfaceBody.drop 512).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 512).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (model rest) BufferBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage512

namespace Stage517

def code (rows : Nat) : ComputeKernel :=
  let vadd_8_ptr : RegionName := "vadd_8"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r99_z = tl.arange($(rows))
    r99_value = tl.where((((r99_z % $(64)) >= $(0)) & ((r99_z % $(64)) < $(64)) & (((r99_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(vadd_8_ptr) + ((((r99_z / $(8192)) % $(2)) * $(4096)) + (((r99_z / $(64)) % $(128)) * $(32)) + ((((r99_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r99_value = r99_value.to(tl.bfloat16)
    r99_value = tl.broadcast_to(r99_value, [$(rows)])
    tl.store($(vslice_backward_1_ptr) + r99_z, r99_value)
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
    (read0 : 8192 ≤ b "vadd_8") (rowsFit : rows ≤ 16384) (write : rows ≤ b "vslice_backward_1") :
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
    (code 16384).surfaceBody = (Kernels.original.surfaceBody.drop 517).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 517).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (model rest) BufferBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage517

namespace Stage522

def code (rows : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_11_ptr : RegionName := "vadd_11"
  triton {
    r100_z = tl.arange($(rows))
    r100_value = (tl.load($(vslice_backward_ptr) + ((((r100_z / $(8192)) % $(2)) * $(8192)) + (((r100_z / $(64)) % $(128)) * $(64)) + (r100_z % $(64))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r100_z / $(8192)) % $(2)) * $(8192)) + (((r100_z / $(64)) % $(128)) * $(64)) + (r100_z % $(64))), dtype=tl.bfloat16))
    r100_value = r100_value.to(tl.bfloat16)
    r100_value = tl.broadcast_to(r100_value, [$(rows)])
    tl.store($(vadd_11_ptr) + r100_z, r100_value)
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
    (read0 : 16384 ≤ b "vslice_backward") (read1 : 16384 ≤ b "vslice_backward_1") (rowsFit : rows ≤ 16384) (write : rows ≤ b "vadd_11") :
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
    (code 16384).surfaceBody = (Kernels.original.surfaceBody.drop 522).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 522).take 5) s t := by
  let t := evaluate rest 16384 s
  have ran : Trace (model rest) BufferBounds.bounds (code 16384).surfaceBody s t.val :=
    ⟨t.property, safe rest 16384 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage522

namespace Stage527

def code (rows : Nat) : ComputeKernel :=
  let vadd_9_ptr : RegionName := "vadd_9"
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  triton {
    r101_z = tl.arange($(rows))
    r101_value = tl.where((((r101_z % $(64)) >= $(1)) & ((r101_z % $(64)) < $(64)) & (((r101_z % $(64)) - $(1)) % $(2) == $(0))), tl.load($(vadd_9_ptr) + ((((r101_z / $(65536)) % $(2)) * $(32768)) + (((r101_z / $(8192)) % $(8)) * $(4096)) + (((r101_z / $(64)) % $(128)) * $(32)) + ((((r101_z % $(64)) - $(1)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r101_value = r101_value.to(tl.bfloat16)
    r101_value = tl.broadcast_to(r101_value, [$(rows)])
    tl.store($(vslice_backward_2_ptr) + r101_z, r101_value)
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
    (read0 : 65536 ≤ b "vadd_9") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vslice_backward_2") :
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
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 527).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 527).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (model rest) BufferBounds.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage527

namespace Stage532

def code (rows : Nat) : ComputeKernel :=
  let vadd_10_ptr : RegionName := "vadd_10"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  triton {
    r102_z = tl.arange($(rows))
    r102_value = tl.where((((r102_z % $(64)) >= $(0)) & ((r102_z % $(64)) < $(64)) & (((r102_z % $(64)) - $(0)) % $(2) == $(0))), tl.load($(vadd_10_ptr) + ((((r102_z / $(65536)) % $(2)) * $(32768)) + (((r102_z / $(8192)) % $(8)) * $(4096)) + (((r102_z / $(64)) % $(128)) * $(32)) + ((((r102_z % $(64)) - $(0)) / $(2)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r102_value = r102_value.to(tl.bfloat16)
    r102_value = tl.broadcast_to(r102_value, [$(rows)])
    tl.store($(vslice_backward_3_ptr) + r102_z, r102_value)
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
    (read0 : 65536 ≤ b "vadd_10") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vslice_backward_3") :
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
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 532).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 532).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (model rest) BufferBounds.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s BufferBounds.bounds (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage532

namespace Stage537

def code (rows : Nat) : ComputeKernel :=
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  let vadd_12_ptr : RegionName := "vadd_12"
  triton {
    r103_z = tl.arange($(rows))
    r103_value = (tl.load($(vslice_backward_2_ptr) + ((((r103_z / $(65536)) % $(2)) * $(65536)) + (((r103_z / $(8192)) % $(8)) * $(8192)) + (((r103_z / $(64)) % $(128)) * $(64)) + (r103_z % $(64))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3_ptr) + ((((r103_z / $(65536)) % $(2)) * $(65536)) + (((r103_z / $(8192)) % $(8)) * $(8192)) + (((r103_z / $(64)) % $(128)) * $(64)) + (r103_z % $(64))), dtype=tl.bfloat16))
    r103_value = r103_value.to(tl.bfloat16)
    r103_value = tl.broadcast_to(r103_value, [$(rows)])
    tl.store($(vadd_12_ptr) + r103_z, r103_value)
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
    (read0 : 131072 ≤ b "vslice_backward_2") (read1 : 131072 ≤ b "vslice_backward_3") (rowsFit : rows ≤ 131072) (write : rows ≤ b "vadd_12") :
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
    (code 131072).surfaceBody = (Kernels.original.surfaceBody.drop 537).take 5 := rfl

attribute [local irreducible] evaluate Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 537).take 5) s t := by
  let t := evaluate rest 131072 s
  have ran : Trace (model rest) BufferBounds.bounds (code 131072).surfaceBody s t.val :=
    ⟨t.property, safe rest 131072 s BufferBounds.bounds (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  exact ⟨t.val, pin ran source⟩

#axiomsClean execute
end Stage537

namespace Stage542

private def plan : Plan :=
  ⟨"r104_z", "r104_value",
    (.map .lane (.remainder .lane 256)), 128,
    ⟨"vbmm_6"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 24576))) (.map (.sub (.map .lane (.remainder .lane 256)) 0) (.times .lane 128))) (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128))) (.quotient .lane 24576)) (.remainder .lane 16)) (.times .lane 24576)) (.map (.map (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 1536)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 256)) 0)) (.remainder .lane 192)) (.times .lane 128))) (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128))),
    ⟨"vbmm_4"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.quotient .lane 16384)) (.remainder .lane 16)) (.times .lane 16384)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.quotient .lane 128)) (.remainder .lane 128)) (.times .lane 128))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 262144)) (.remainder .lane 2)) (.times .lane 131072)) (.map (.map (.map .lane (.quotient .lane 32768)) (.remainder .lane 8)) (.times .lane 16384))) (.map (.map (.map .lane (.quotient .lane 256)) (.remainder .lane 128)) (.times .lane 128))) (.sub (.map .lane (.remainder .lane 256)) 128)) (.remainder .lane 128)))⟩

private theorem exact_source :
    local_mla_fa4_hd256_absorb_dx.SelectionStage.code plan "vcat_6" 524288 = (Kernels.original.surfaceBody.drop 542).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < BufferBounds.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 262144) % 2) * 196608) + (((i / 32768) % 8) * 24576)) + (((i % 256) - 0) * 128)) + ((i / 256) % 128)) / 24576) % 16) * 24576) + (((((((i / 262144) % 2) * 1536) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) % 192) * 128)) + ((i / 256) % 128)) < BufferBounds.bounds "vbmm_6"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 24576) + (a2 % 192 * 128)) + a3 % 128) < 393216 := by omega
  exact (fit (((((((i / 262144) % 2) * 196608) + (((i / 32768) % 8) * 24576)) + (((i % 256) - 0) * 128)) + ((i / 256) % 128)) / 24576) (((((i / 262144) % 2) * 1536) + (((i / 32768) % 8) * 192)) + ((i % 256) - 0)) (i / 256)).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < BufferBounds.bounds (Region.cast plan.rightSource) := by
  change (((((((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 16384) % 16) * 16384) + (((((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 128) % 128) * 128)) + (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) % 128)) < BufferBounds.bounds "vbmm_4"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 16384) + (a2 % 128 * 128)) + a3 % 128) < 262144 := by omega
  exact (fit (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 16384) (((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128)) / 128) ((((((i / 262144) % 2) * 131072) + (((i / 32768) % 8) * 16384)) + (((i / 256) % 128) * 128)) + ((i % 256) - 128))).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 542).take 5) s t := by
  obtain ⟨t, ran, _⟩ := local_mla_fa4_hd256_absorb_dx.SelectionStage.execute (model rest) BufferBounds.bounds
    plan "vcat_6" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute

attribute [local irreducible] Kernels.original in
theorem execute_nan (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vbmm_6" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 542).take 5) s t ∧ t.mem "vcat_6" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨t, ran, readback⟩ := local_mla_fa4_hd256_absorb_dx.SelectionStage.execute (model rest) BufferBounds.bounds
    plan "vcat_6" 524288 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  refine ⟨t, pin ran exact_source, (readback ⟨0, by decide⟩).trans ?_⟩
  have chosen : plan.test.offset 0 < plan.threshold := by decide +kernel
  have address : plan.leftIndex.offset 0 = 0 := by decide +kernel
  simp only [Plan.words, Fin.val_mk, if_pos chosen, address]
  rw [show Region.cast plan.leftSource = "vbmm_6" from rfl, incoming, read_bf]
  rfl

#axiomsClean execute_nan
end Stage542

namespace Stage547

private def plan : Plan :=
  ⟨"r105_z", "r105_value",
    (.map .lane (.remainder .lane 192)), 128,
    ⟨"vbmm_7"⟩, (.add (.add (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 24576))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 24576)) (.remainder .lane 16)) (.times .lane 24576)) (.map (.map (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 24576))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 192))) (.map (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 196608)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 24576))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 192))) (.sub (.map .lane (.remainder .lane 192)) 0)) (.remainder .lane 192))),
    ⟨"vadd_12"⟩, (.add (.add (.add (.map (.map (.map .lane (.quotient .lane 196608)) (.remainder .lane 2)) (.times .lane 65536)) (.map (.map (.map .lane (.quotient .lane 24576)) (.remainder .lane 8)) (.times .lane 8192))) (.map (.map (.map .lane (.quotient .lane 192)) (.remainder .lane 128)) (.times .lane 64))) (.map (.sub (.map .lane (.remainder .lane 192)) 128) (.remainder .lane 64)))⟩

private theorem exact_source :
    local_mla_fa4_hd256_absorb_dx.SelectionStage.code plan "vcat_7" 393216 = (Kernels.original.surfaceBody.drop 547).take 5 := rfl

private theorem left_fit (i : Nat) :
    plan.leftIndex.offset i < BufferBounds.bounds (Region.cast plan.leftSource) := by
  change (((((((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0)) / 24576) % 16) * 24576) + (((((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0)) / 192) % 128) * 192)) + (((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0)) % 192)) < BufferBounds.bounds "vbmm_7"
  have fit (a1 a2 a3 : Nat) : (((a1 % 16 * 24576) + (a2 % 128 * 192)) + a3 % 192) < 393216 := by omega
  exact (fit (((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0)) / 24576) (((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0)) / 192) ((((((i / 196608) % 2) * 196608) + (((i / 24576) % 8) * 24576)) + (((i / 192) % 128) * 192)) + ((i % 192) - 0))).trans_le (by decide +kernel)

private theorem right_fit (i : Nat) :
    plan.rightIndex.offset i < BufferBounds.bounds (Region.cast plan.rightSource) := by
  change ((((((i / 196608) % 2) * 65536) + (((i / 24576) % 8) * 8192)) + (((i / 192) % 128) * 64)) + (((i % 192) - 128) % 64)) < BufferBounds.bounds "vadd_12"
  have fit (a1 a2 a3 a4 : Nat) : ((((a1 % 2 * 65536) + (a2 % 8 * 8192)) + (a3 % 128 * 64)) + a4 % 64) < 131072 := by omega
  exact (fit (i / 196608) (i / 24576) (i / 192) ((i % 192) - 128)).trans_le (by decide +kernel)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (model rest) BufferBounds.bounds
      ((Kernels.original.surfaceBody.drop 547).take 5) s t := by
  obtain ⟨t, ran, _⟩ := local_mla_fa4_hd256_absorb_dx.SelectionStage.execute (model rest) BufferBounds.bounds
    plan "vcat_7" 393216 s (by intro w; rfl) (by decide +kernel)
    left_fit right_fit (by decide +kernel)
  exact ⟨t, pin ran exact_source⟩

#axiomsClean execute
end Stage547

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceDense
