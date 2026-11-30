import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def rowSumSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
  r4_z = tl.arange($(rows))
  r4_lane = tl.arange($(16))
  r4_value = tl.sum(tl.load($(input) + ((r4_z[:, None] * $(16)) + r4_lane[None, :]), dtype=tl.float32), axis=1)
  r4_value = r4_value.to(tl.float32)
  r4_value = tl.broadcast_to(r4_value, [$(rows)])
  tl.store($(output) + r4_z, r4_value)
}

theorem original_row_sum_source :
    original4.surfaceBody = (rowSumSource 32 "vsigmoid" "vsum_1").surfaceBody := rfl

theorem candidate_row_sum_source :
    candidate4.surfaceBody = (rowSumSource 32 "candidate_vsigmoid" "candidate_vsum_1").surfaceBody := rfl

def rowSumRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (rowSumSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [rowSumSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem rowSum_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows * 16 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (rowSumSource rows input output).surfaceBody s := by
  simp [rowSumSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  constructor
  · intro row lane
    apply Nat.lt_of_lt_of_le _ inputBound
    have rowBound := row.isLt
    have laneBound := lane.isLt
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem rowSum_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (rowSumRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [rowSumRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

def orderedRowSum (row : Nat) (values : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  (List.finRange 16).foldl (fun acc lane => FP.add .ieeeValue acc (values (row * 16 + lane.val)))
    (FP.Value.zero .fp32)

theorem rowSum_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (read : ∀ off < rows * 16, s.mem input off = Cell.mk .real (store32 (values off)))
    (row : Nat) (inside : row < rows) :
    (rowSumRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedRowSum row values)) := by
  let loaded := fun lane : Fin 16 =>
    ((s.mem input (row * 16 + lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 16 => values (row * 16 + lane.val) := by
    funext lane
    have valid : row * 16 + lane.val < rows * 16 := by
      have := lane.isLt
      omega
    dsimp only [loaded]
    rw [read _ valid]
    rfl
  let publish := fun items : Fin 16 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 16).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [rowSumRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  exact equal

#axiomsClean original_row_sum_source
#axiomsClean candidate_row_sum_source
#axiomsClean rowSumRun
#axiomsClean rowSum_safe
#axiomsClean rowSum_frame
#axiomsClean rowSum_values

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward
