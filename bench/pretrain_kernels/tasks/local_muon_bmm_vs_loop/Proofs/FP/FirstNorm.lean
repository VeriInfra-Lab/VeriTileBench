import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.ReductionModel
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstNorm

open VeriTile Triton FP FP.Structural
open ReductionModel (model ordered row_sum)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1600

private theorem one_index : TileShape.allIndices [1] = [(0, PUnit.unit)] := by rfl
attribute [local irreducible] TileShape.allIndices List.finRange

namespace Original

def originalCode (stem : String) (inputBuffer outputBuffer : RegionName) : ComputeKernel :=
  muon_register_template ["r3_z" => stem ++ "_z", "r3_value" => stem ++ "_value", "r3_lane" => stem ++ "_lane"]
  (triton {
    r3_z = tl.arange($(1))
    r3_lane = tl.arange($(32768))
    r3_value = tl.sqrt(tl.sum(tl.load($(inputBuffer) + (((r3_lane[None, :] % $(256)) * $(128)) + ((r3_lane[None, :] / $(256)) % $(128))), dtype=tl.bfloat16) * tl.load($(inputBuffer) + (((r3_lane[None, :] % $(256)) * $(128)) + ((r3_lane[None, :] / $(256)) % $(128))), dtype=tl.bfloat16), axis=1))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(1)])
    tl.store($(outputBuffer) + r3_z, r3_value)
  })

def runOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (s : State α) :
    {t : State α // run (model M) (originalCode stem inputBuffer outputBuffer).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, row_sum, model]
  rfl

theorem safeOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (s : State α)
    (bounds : RegionName → Nat) (input : 1 * 32768 ≤ bounds inputBuffer)
    (output : 1 ≤ bounds outputBuffer) :
    Safety.traceSafeList (model M) bounds (originalCode stem inputBuffer outputBuffer).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, row_sum, model,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have inRow := i.isLt
    try have inColumn := j.isLt
    first
    | exact Nat.zero_lt_of_lt output
    | exact i.isLt.trans_le output
    | refine Nat.lt_of_lt_of_le ?_ input
      omega

theorem frameOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ outputBuffer ∨ 1 ≤ i) :
    (runOriginal M stem inputBuffer outputBuffer s).val.mem r i = s.mem r i := by
  simp only [runOriginal, one_index, List.foldl_cons, List.foldl_nil]
  exact State.write_other _ outputBuffer r 0 i _ (outside.imp id (by omega))

#axiomsClean safeOriginal
#axiomsClean frameOriginal

end Original

abbrev originalCode := Original.originalCode "r3" "vlerp_1" "vlinalg_vector_norm"
abbrev runOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.runOriginal M "r3" "vlerp_1" "vlinalg_vector_norm"
abbrev safeOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.safeOriginal M "r3" "vlerp_1" "vlinalg_vector_norm"
abbrev frameOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.frameOriginal M "r3" "vlerp_1" "vlinalg_vector_norm"

theorem original_source : originalCode.surfaceBody = StageSources.originalStages[3]! := rfl

def candidateCode (rows : Nat) : ComputeKernel :=
  let candidate_vlerp_1_ptr : RegionName := "candidate_vlerp_1"
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  triton {
    r2_z = tl.arange($(rows))
    r2_lane = tl.arange($(32768))
    r2_value = tl.sqrt(tl.sum(tl.load($(candidate_vlerp_1_ptr) + ((r2_z[:, None] * $(32768)) + ((r2_lane[None, :] % $(256)) * $(128)) + ((r2_lane[None, :] / $(256)) % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vlerp_1_ptr) + ((r2_z[:, None] * $(32768)) + ((r2_lane[None, :] % $(256)) * $(128)) + ((r2_lane[None, :] / $(256)) % $(128))), dtype=tl.bfloat16), axis=1))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(rows)])
    tl.store($(candidate_vlinalg_vector_norm_ptr) + r2_z, r2_value)
  }

theorem candidate_source : (candidateCode 4).surfaceBody = StageSources.candidateStages[2]! := rfl

def runCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) :
    {t : State α // run (model M) (candidateCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, row_sum, model]
  rfl

theorem safeCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α)
    (bounds : RegionName → Nat) (input : rows * 32768 ≤ bounds "candidate_vlerp_1")
    (output : rows ≤ bounds "candidate_vlinalg_vector_norm") :
    Safety.traceSafeList (model M) bounds (candidateCode rows).surfaceBody s := by
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, row_sum, model,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have inRow := i.isLt
    try have inColumn := j.isLt
    first
    | exact Nat.zero_lt_of_lt output
    | exact i.isLt.trans_le output
    | refine Nat.lt_of_lt_of_le ?_ input
      omega

theorem frameCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vlinalg_vector_norm" ∨ rows ≤ i) :
    (runCandidate M rows s).val.mem r i = s.mem r i := by
  simp only [runCandidate]
  exact DenseRoundtrip.dense_frame rows "candidate_vlinalg_vector_norm" _ _ r i outside

#axiomsClean candidate_source
#axiomsClean safeCandidate
#axiomsClean frameCandidate

theorem row_norm_agrees_regions {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (rows : Nat)
    (s t : State α) (row : Fin rows)
    (loaded : ∀ i < 32768,
      s.mem inputBuffer i = t.mem "candidate_vlerp_1" (row.val * 32768 + i)) :
    (Original.runOriginal M stem inputBuffer outputBuffer s).val.mem outputBuffer 0 =
      (runCandidate M rows t).val.mem "candidate_vlinalg_vector_norm" row.val := by
  simp only [Original.runOriginal, runCandidate, one_index, List.foldl_cons, List.foldl_nil, State.write_same]
  rw [PointwiseScratch.dense_at rows "candidate_vlinalg_vector_norm" _ _ _ row.isLt]
  try dsimp only
  have join (j : Fin 32768) : j.val % 256 * 128 + j.val / 256 % 128 < 32768 := by omega
  simp (disch := solve | exact join _ | omega) only [loaded, Nat.add_assoc]
  try rfl

#axiomsClean row_norm_agrees_regions

abbrev row_norm_agrees {α : Type} [Inhabited α] (M : Algebra α) :=
  row_norm_agrees_regions M "r3" "vlerp_1" "vlinalg_vector_norm"

#axiomsClean row_norm_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstNorm
