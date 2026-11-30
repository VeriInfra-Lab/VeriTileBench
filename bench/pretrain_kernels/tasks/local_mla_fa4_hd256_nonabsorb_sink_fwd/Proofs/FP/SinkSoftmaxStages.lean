import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkSoftmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmaxStages

open VeriTile Triton FP FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (witnessRest elementary sum_fp32 sum_real max_fp32 max_real
  canonical_fp32_load)
open SinkPreparation (model literalRest)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 2000
attribute [local irreducible] TileShape.allIndices List.finRange

private abbrev primitive (rest : Algebra Word) : Algebra Word :=
  projectionRest (witnessRest (literalRest rest))

private abbrev rowModel (rest : Algebra Word) : Algebra Word := elementary (primitive rest)

def originalCode (rows : Nat) : ComputeKernel :=
  let vto_copy_22_ptr : RegionName := "vto_copy_22"
  let vsoftmax_ptr : RegionName := "vsoftmax"
  triton {
    r61_z = tl.arange($(rows))
    r61_lane = tl.arange($(129))
    r61_row_values = tl.load($(vto_copy_22_ptr) + ((((r61_z[:, None] / $(132096)) % $(2)) * $(132096)) + (((r61_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r61_z[:, None] / $(129)) % $(128)) * $(129)) + (r61_lane[None, :] % $(129))), dtype=tl.float32)
    r61_maximum = tl.max(r61_row_values, axis=1, keep_dims=true)
    r61_weights = tl.exp(r61_row_values - r61_maximum)
    r61_total = tl.sum(r61_weights, axis=1)
    r61_maximum = tl.max(r61_row_values, axis=1)
    r61_value = tl.exp(tl.load($(vto_copy_22_ptr) + ((((r61_z / $(132096)) % $(2)) * $(132096)) + (((r61_z / $(16512)) % $(8)) * $(16512)) + (((r61_z / $(129)) % $(128)) * $(129)) + (r61_z % $(129))), dtype=tl.float32) - r61_maximum) / r61_total
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(rows)])
    tl.store($(vsoftmax_ptr) + r61_z, r61_value)
  }

theorem original_source :
    (originalCode 264192).surfaceBody = StageSources.originalStages[61]! := rfl

def runOriginal (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (originalCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

theorem safeOriginal (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (input : 264192 ≤ bounds "vto_copy_22")
    (output : rows ≤ bounds "vsoftmax") :
    Safety.traceSafeList (model rest) bounds (originalCode rows).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have first := i.isLt
    try have second := j.isLt
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameOriginal (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "vsoftmax" ∨ rows ≤ i) :
    (runOriginal rest rows s).val.mem r i = s.mem r i := by
  simp only [runOriginal]
  exact DenseRoundtrip.dense_frame rows "vsoftmax" _ _ r i outside

def originalAddress (row lane : Nat) : Nat := (row / 132096 % 2) * 132096 + (row / 16512 % 8) * 16512 + (row / 129 % 128) * 129 + lane % 129

def originalRow (rows : Nat) (s : State Word) : Values Word .real [rows,129] :=
  fun j => (s.mem "vto_copy_22" (originalAddress j.1.val j.2.1.val)).read .real

theorem original_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runOriginal rest rows s).val.mem "vsoftmax" i.val =
      Cell.mk .real (SinkSoftmax.rowValue (rowModel rest) (originalRow rows s) i
        ((s.mem "vto_copy_22" (originalAddress i.val (i.val % 129))).read .real)) := by
  simp only [runOriginal]
  rw [PointwiseScratch.dense_at rows "vsoftmax" _ _ _ i.isLt]
  have valid : i.val % 129 < 129 := Nat.mod_lt _ (by decide)
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load, originalAddress, Nat.mod_eq_of_lt valid]
  rfl

#axiomsClean original_source
#axiomsClean safeOriginal
#axiomsClean frameOriginal
#axiomsClean original_at

def candidateFirstCode (rows : Nat) : ComputeKernel :=
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  triton {
    r65_z = tl.arange($(rows))
    r65_lane = tl.arange($(129))
    r65_row_values = tl.load($(candidate_vcat_4_ptr) + ((((r65_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r65_z[:, None] / $(129)) % $(128)) * $(129)) + (r65_lane[None, :] % $(129))), dtype=tl.float32)
    r65_maximum = tl.max(r65_row_values, axis=1, keep_dims=true)
    r65_weights = tl.exp(r65_row_values - r65_maximum)
    r65_total = tl.sum(r65_weights, axis=1)
    r65_maximum = tl.max(r65_row_values, axis=1)
    r65_value = tl.exp(tl.load($(candidate_vcat_4_ptr) + ((((r65_z / $(16512)) % $(8)) * $(16512)) + (((r65_z / $(129)) % $(128)) * $(129)) + (r65_z % $(129))), dtype=tl.float32) - r65_maximum) / r65_total
    r65_value = r65_value.to(tl.float32)
    r65_value = tl.broadcast_to(r65_value, [$(rows)])
    tl.store($(candidate_vsoftmax_ptr) + r65_z, r65_value)
  }

theorem candidateFirst_source :
    (candidateFirstCode 132096).surfaceBody = StageSources.candidateStages[65]! := rfl

def runCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (candidateFirstCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateFirstCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

theorem safeCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (input : 132096 ≤ bounds "candidate_vcat_4")
    (output : rows ≤ bounds "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) bounds (candidateFirstCode rows).surfaceBody s := by
  simp [candidateFirstCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have first := i.isLt
    try have second := j.isLt
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameCandidateFirst (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vsoftmax" ∨ rows ≤ i) :
    (runCandidateFirst rest rows s).val.mem r i = s.mem r i := by
  simp only [runCandidateFirst]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r i outside

def candidateFirstAddress (row lane : Nat) : Nat := (row / 16512 % 8) * 16512 + (row / 129 % 128) * 129 + lane % 129

def candidateFirstRow (rows : Nat) (s : State Word) : Values Word .real [rows,129] :=
  fun j => (s.mem "candidate_vcat_4" (candidateFirstAddress j.1.val j.2.1.val)).read .real

theorem candidateFirst_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidateFirst rest rows s).val.mem "candidate_vsoftmax" i.val =
      Cell.mk .real (SinkSoftmax.rowValue (rowModel rest) (candidateFirstRow rows s) i
        ((s.mem "candidate_vcat_4" (candidateFirstAddress i.val (i.val % 129))).read .real)) := by
  simp only [runCandidateFirst]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ _ i.isLt]
  have valid : i.val % 129 < 129 := Nat.mod_lt _ (by decide)
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load, candidateFirstAddress, Nat.mod_eq_of_lt valid]
  rfl

#axiomsClean candidateFirst_source
#axiomsClean safeCandidateFirst
#axiomsClean frameCandidateFirst
#axiomsClean candidateFirst_at

def candidateSecondCode (rows : Nat) : ComputeKernel :=
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  let candidate_vsoftmax_1_ptr : RegionName := "candidate_vsoftmax_1"
  triton {
    r78_z = tl.arange($(rows))
    r78_lane = tl.arange($(129))
    r78_row_values = tl.load($(candidate_vcat_5_ptr) + ((((r78_z[:, None] / $(16512)) % $(8)) * $(16512)) + (((r78_z[:, None] / $(129)) % $(128)) * $(129)) + (r78_lane[None, :] % $(129))), dtype=tl.float32)
    r78_maximum = tl.max(r78_row_values, axis=1, keep_dims=true)
    r78_weights = tl.exp(r78_row_values - r78_maximum)
    r78_total = tl.sum(r78_weights, axis=1)
    r78_maximum = tl.max(r78_row_values, axis=1)
    r78_value = tl.exp(tl.load($(candidate_vcat_5_ptr) + ((((r78_z / $(16512)) % $(8)) * $(16512)) + (((r78_z / $(129)) % $(128)) * $(129)) + (r78_z % $(129))), dtype=tl.float32) - r78_maximum) / r78_total
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(candidate_vsoftmax_1_ptr) + r78_z, r78_value)
  }

theorem candidateSecond_source :
    (candidateSecondCode 132096).surfaceBody = StageSources.candidateStages[78]! := rfl

def runCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (candidateSecondCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateSecondCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

theorem safeCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word)
    (bounds : RegionName → Nat) (input : 132096 ≤ bounds "candidate_vcat_5")
    (output : rows ≤ bounds "candidate_vsoftmax_1") :
    Safety.traceSafeList (model rest) bounds (candidateSecondCode rows).surfaceBody s := by
  simp [candidateSecondCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have first := i.isLt
    try have second := j.isLt
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frameCandidateSecond (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vsoftmax_1" ∨ rows ≤ i) :
    (runCandidateSecond rest rows s).val.mem r i = s.mem r i := by
  simp only [runCandidateSecond]
  exact DenseRoundtrip.dense_frame rows "candidate_vsoftmax_1" _ _ r i outside

def candidateSecondAddress (row lane : Nat) : Nat := (row / 16512 % 8) * 16512 + (row / 129 % 128) * 129 + lane % 129

def candidateSecondRow (rows : Nat) (s : State Word) : Values Word .real [rows,129] :=
  fun j => (s.mem "candidate_vcat_5" (candidateSecondAddress j.1.val j.2.1.val)).read .real

theorem candidateSecond_at (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows) :
    (runCandidateSecond rest rows s).val.mem "candidate_vsoftmax_1" i.val =
      Cell.mk .real (SinkSoftmax.rowValue (rowModel rest) (candidateSecondRow rows s) i
        ((s.mem "candidate_vcat_5" (candidateSecondAddress i.val (i.val % 129))).read .real)) := by
  simp only [runCandidateSecond]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax_1" _ _ _ i.isLt]
  have valid : i.val % 129 < 129 := Nat.mod_lt _ (by decide)
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk,
    canonical_fp32_load, candidateSecondAddress, Nat.mod_eq_of_lt valid]
  rfl

#axiomsClean candidateSecond_source
#axiomsClean safeCandidateSecond
#axiomsClean frameCandidateSecond
#axiomsClean candidateSecond_at

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkSoftmaxStages
