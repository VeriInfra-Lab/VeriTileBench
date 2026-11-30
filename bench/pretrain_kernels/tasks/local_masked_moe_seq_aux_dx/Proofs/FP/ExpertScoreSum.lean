import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ExpertCountStage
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

def orderedExpertSum (offset : Nat) (values : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  (List.finRange 8).foldl (fun acc lane => FP.add .ieeeValue acc (values (ExpertCount.address offset lane.val)))
    (FP.Value.zero .fp32)

private theorem original_expert_sum_address (offset lane : Nat) :
    (lane * 64 + offset) / 16 % 4 * 128 + lane * 16 + (lane * 64 + offset) % 16 =
      ExpertCount.address offset lane := by
  unfold ExpertCount.address
  omega

def originalExpertSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r27_z = tl.arange($(rows))
    r27_lane = tl.arange($(8))
    r27_value = tl.sum(tl.load($(input) + ((((((r27_lane[None, :] * $(64)) + r27_z[:, None]) / $(16)) % $(4)) * $(128)) + (r27_lane[None, :] * $(16)) + (((r27_lane[None, :] * $(64)) + r27_z[:, None]) % $(16))), dtype=tl.float32), axis=1)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(rows)])
    tl.store($(output) + r27_z, r27_value)
  }

theorem originalExpert_source :
    original27.surfaceBody = (originalExpertSource 64 "vmul" "vsum_4").surfaceBody := rfl

def originalExpertRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalExpertSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalExpertSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem originalExpert_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalExpertSource rows input output).surfaceBody s := by
  simp [originalExpertSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  constructor
  · intro row lane
    apply Nat.lt_of_lt_of_le _ inputBound
    change (lane.val * 64 + row.val) / 16 % 4 * 128 + lane.val * 16 +
      (lane.val * 64 + row.val) % 16 < 512
    rw [original_expert_sum_address]
    unfold ExpertCount.address
    have laneBound := lane.isLt
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem originalExpert_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalExpertRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalExpertRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem originalExpert_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (read : ∀ off < 512, s.mem input off = Cell.mk .real (store32 (values off)))
    (row : Nat) (inside : row < rows) :
    (originalExpertRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedExpertSum row values)) := by
  let loaded := fun lane : Fin 8 =>
    ((s.mem input (ExpertCount.address row lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 8 => values (ExpertCount.address row lane.val) := by
    funext lane
    have valid : ExpertCount.address row lane.val < 512 := by
      unfold ExpertCount.address
      have := lane.isLt
      omega
    dsimp only [loaded]
    rw [read _ valid]
    rfl
  let publish := fun items : Fin 8 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 8).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [originalExpertRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  change Cell.mk .real (store32 ((List.finRange 8).foldl
    (fun acc lane => FP.add .ieeeValue acc
      ((s.mem input ((lane.val * 64 + row) / 16 % 4 * 128 + lane.val * 16 +
        (lane.val * 64 + row) % 16)).read .real).f32) (FP.Value.zero .fp32))) = _
  simp only [original_expert_sum_address]
  exact equal

#axiomsClean originalExpert_source
#axiomsClean originalExpert_safe
#axiomsClean originalExpert_frame
#axiomsClean originalExpert_values

def candidateExpertSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r18_z = tl.arange($(rows))
    r18_lane = tl.arange($(8))
    r18_value = tl.sum(tl.load($(input) + ((((r18_z[:, None] / $(16)) % $(4)) * $(128)) + (r18_lane[None, :] * $(16)) + (r18_z[:, None] % $(16))), dtype=tl.float32), axis=1)
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(rows)])
    tl.store($(output) + r18_z, r18_value)
  }

theorem candidateExpert_source :
    candidate18.surfaceBody = (candidateExpertSource 64 "candidate_vmul_1" "candidate_vsum_3").surfaceBody := rfl

def candidateExpertRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateExpertSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateExpertSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem candidateExpert_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateExpertSource rows input output).surfaceBody s := by
  simp [candidateExpertSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, integralFloorDiv, integralMod, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  constructor
  · intro row lane
    apply Nat.lt_of_lt_of_le _ inputBound
    change ExpertCount.address row.val lane.val < 512
    unfold ExpertCount.address
    have laneBound := lane.isLt
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem candidateExpert_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateExpertRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [candidateExpertRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem candidateExpert_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (read : ∀ off < 512, s.mem input off = Cell.mk .real (store32 (values off)))
    (row : Nat) (inside : row < rows) :
    (candidateExpertRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedExpertSum row values)) := by
  let loaded := fun lane : Fin 8 =>
    ((s.mem input (ExpertCount.address row lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 8 => values (ExpertCount.address row lane.val) := by
    funext lane
    have valid : ExpertCount.address row lane.val < 512 := by
      unfold ExpertCount.address
      have := lane.isLt
      omega
    dsimp only [loaded]
    rw [read _ valid]
    rfl
  let publish := fun items : Fin 8 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 8).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [candidateExpertRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  exact equal

#axiomsClean candidateExpert_source
#axiomsClean candidateExpert_safe
#axiomsClean candidateExpert_frame
#axiomsClean candidateExpert_values

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward
