import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RowSumStage
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalSource
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateSource

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def originalGradientSumSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r41_z = tl.arange($(rows))
    r41_lane = tl.arange($(16))
    r41_value = tl.sum(tl.load($(input) + ((r41_z[:, None] * $(16)) + r41_lane[None, :]), dtype=tl.float32), axis=1)
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(rows)])
    tl.store($(output) + r41_z, r41_value)
  }

theorem originalGradientSum_source :
    original41.surfaceBody = (originalGradientSumSource 32 "vmul_8" "vsum_6").surfaceBody := rfl

def originalGradientSumRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalGradientSumSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalGradientSumSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem originalGradientSum_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows * 16 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalGradientSumSource rows input output).surfaceBody s := by
  simp [originalGradientSumSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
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

theorem originalGradientSum_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalGradientSumRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalGradientSumRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem originalGradientSum_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (row : Nat) (inside : row < rows)
    (read : ∀ lane : Fin 16, s.mem input (row * 16 + lane.val) =
      Cell.mk .real (store32 (values (row * 16 + lane.val)))) :
    (originalGradientSumRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedRowSum row values)) := by
  let loaded := fun lane : Fin 16 =>
    ((s.mem input (row * 16 + lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 16 => values (row * 16 + lane.val) := by
    funext lane
    dsimp only [loaded]
    rw [read lane]
    rfl
  let publish := fun items : Fin 16 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 16).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [originalGradientSumRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  exact equal

#axiomsClean originalGradientSum_source
#axiomsClean originalGradientSum_safe
#axiomsClean originalGradientSum_frame
#axiomsClean originalGradientSum_values

def originalPublishSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    z = tl.arange($(rows))
    value = tl.load($(input) + ((((z / $(16)) % $(32)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(output) + z, value)
  }

theorem originalPublish_source :
    original45.surfaceBody = (originalPublishSource 512 "vto_copy_5" "out").surfaceBody := rfl

def originalPublishRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (originalPublishSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalPublishSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, integralFloorDiv, integralMod]
  rfl

theorem originalPublish_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (originalPublishSource rows input output).surfaceBody s := by
  simp [originalPublishSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, integralFloorDiv, integralMod]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem originalPublish_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (originalPublishRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [originalPublishRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem originalPublish_value (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fit : rows ≤ 512) (off : Nat) (inside : off < rows) (value : FP.Value .bf16)
    (stored : s.mem input off = Cell.mk .bf16 (store16 value)) :
    (originalPublishRun rest rows input output s).val.mem output off = Cell.mk .bf16 (store16 value) := by
  simp only [originalPublishRun]
  rw [PointwiseScratch.dense_at rows output _ _ off inside]
  dsimp only
  have index : off / 16 % 32 * 16 + off % 16 = off := by
    rw [Nat.mod_eq_of_lt (show off / 16 < 32 by omega)]
    exact Nat.div_add_mod' _ _
  simp only [index, stored, Cell.read_same]

#axiomsClean originalPublish_source
#axiomsClean originalPublish_safe
#axiomsClean originalPublish_frame
#axiomsClean originalPublish_value

def candidateGradientSumSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    r39_z = tl.arange($(rows))
    r39_lane = tl.arange($(16))
    r39_value = tl.sum(tl.load($(input) + ((r39_z[:, None] * $(16)) + r39_lane[None, :]), dtype=tl.float32), axis=1)
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(rows)])
    tl.store($(output) + r39_z, r39_value)
  }

theorem candidateGradientSum_source :
    candidate39.surfaceBody = (candidateGradientSumSource 32 "candidate_vmul_8" "candidate_vsum_6").surfaceBody := rfl

def candidateGradientSumRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidateGradientSumSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateGradientSumSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat,
    toFloat, Region.cast, store, State.scatter_regs, model, arithmeticModel, withWitnessSigmoid,
    PermuteProbabilityPair.model, PermutePair.profile]
  rfl

theorem candidateGradientSum_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : rows * 16 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidateGradientSumSource rows input output).surfaceBody s := by
  simp [candidateGradientSumSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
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

theorem candidateGradientSum_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidateGradientSumRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [candidateGradientSumRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem candidateGradientSum_values (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (values : Nat → FP.Value .fp32)
    (row : Nat) (inside : row < rows)
    (read : ∀ lane : Fin 16, s.mem input (row * 16 + lane.val) =
      Cell.mk .real (store32 (values (row * 16 + lane.val)))) :
    (candidateGradientSumRun rest rows input output s).val.mem output row =
      Cell.mk .real (store32 (orderedRowSum row values)) := by
  let loaded := fun lane : Fin 16 =>
    ((s.mem input (row * 16 + lane.val)).read .real).f32
  have cells : loaded = fun lane : Fin 16 => values (row * 16 + lane.val) := by
    funext lane
    dsimp only [loaded]
    rw [read lane]
    rfl
  let publish := fun items : Fin 16 → FP.Value .fp32 =>
    Cell.mk .real (store32 ((List.finRange 16).foldl
      (fun acc lane => FP.add .ieeeValue acc (items lane)) (FP.Value.zero .fp32)))
  have equal := congrArg publish cells
  simp only [candidateGradientSumRun]
  rw [PointwiseScratch.dense_at rows output _ _ row inside]
  exact equal

#axiomsClean candidateGradientSum_source
#axiomsClean candidateGradientSum_safe
#axiomsClean candidateGradientSum_frame
#axiomsClean candidateGradientSum_values

def candidatePublishSource (rows : Nat) (input output : RegionName) : ComputeKernel := triton {
    z = tl.arange($(rows))
    value = tl.load($(input) + ((((z / $(16)) % $(32)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(output) + z, value)
  }

theorem candidatePublish_source :
    candidate43.surfaceBody = (candidatePublishSource 512 "candidate_vto_copy_3" "out").surfaceBody := rfl

def candidatePublishRun (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word) :
    {t : State Word // run (model rest) (candidatePublishSource rows input output).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidatePublishSource, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, integralFloorDiv, integralMod]
  rfl

theorem candidatePublish_safe (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (bounds : RegionName → Nat) (inputBound : 512 ≤ bounds input)
    (outputBound : rows ≤ bounds output) (s : State Word) :
    Safety.traceSafeList (model rest) bounds (candidatePublishSource rows input output).surfaceBody s := by
  simp [candidatePublishSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ofFloat, toFloat,
    Region.cast, store, State.scatter_regs, integralFloorDiv, integralMod]
  constructor
  · intro i
    apply Nat.lt_of_lt_of_le _ inputBound
    omega
  · intro i
    exact i.isLt.trans_le outputBound

theorem candidatePublish_frame (rest : Algebra Word) (rows : Nat) (input output : RegionName)
    (s : State Word) (r : RegionName) (off : Nat) (outside : r ≠ output ∨ rows ≤ off) :
    (candidatePublishRun rest rows input output s).val.mem r off = s.mem r off := by
  simp only [candidatePublishRun]
  exact DenseRoundtrip.dense_frame rows output _ _ r off outside

theorem candidatePublish_value (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fit : rows ≤ 512) (off : Nat) (inside : off < rows) (value : FP.Value .bf16)
    (stored : s.mem input off = Cell.mk .bf16 (store16 value)) :
    (candidatePublishRun rest rows input output s).val.mem output off = Cell.mk .bf16 (store16 value) := by
  simp only [candidatePublishRun]
  rw [PointwiseScratch.dense_at rows output _ _ off inside]
  dsimp only
  have index : off / 16 % 32 * 16 + off % 16 = off := by
    rw [Nat.mod_eq_of_lt (show off / 16 < 32 by omega)]
    exact Nat.div_add_mod' _ _
  simp only [index, stored, Cell.read_same]

#axiomsClean candidatePublish_source
#axiomsClean candidatePublish_safe
#axiomsClean candidatePublish_frame
#axiomsClean candidatePublish_value

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward
