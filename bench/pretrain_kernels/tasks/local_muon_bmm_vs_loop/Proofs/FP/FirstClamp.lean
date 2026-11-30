import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstClamp

open VeriTile Triton FP FP.Structural

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1600

private theorem one_index : TileShape.allIndices [1] = [(0, PUnit.unit)] := by rfl
attribute [local irreducible] TileShape.allIndices List.finRange

namespace Original

def originalCode (stem : String) (inputBuffer outputBuffer : RegionName) : ComputeKernel :=
  muon_register_template ["r4_z" => stem ++ "_z", "r4_value" => stem ++ "_value"]
  (triton {
    r4_z = tl.arange($(1))
    r4_value = tl.maximum(tl.load($(inputBuffer) + $(0), dtype=tl.bfloat16), tl.cast(0.0000001, tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(1)])
    tl.store($(outputBuffer) + r4_z, r4_value)
  })

def runOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (s : State α) :
    {t : State α // run M (originalCode stem inputBuffer outputBuffer).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (s : State α)
    (bounds : RegionName → Nat) (input : 1 ≤ bounds inputBuffer)
    (output : 1 ≤ bounds outputBuffer) :
    Safety.traceSafeList M bounds (originalCode stem inputBuffer outputBuffer).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have inRow := i.isLt
    first
    | exact Nat.zero_lt_of_lt output
    | exact Nat.zero_lt_of_lt input
    | exact i.isLt.trans_le output
    | exact i.isLt.trans_le input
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

abbrev originalCode := Original.originalCode "r4" "vlinalg_vector_norm" "vclamp"
abbrev runOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.runOriginal M "r4" "vlinalg_vector_norm" "vclamp"
abbrev safeOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.safeOriginal M "r4" "vlinalg_vector_norm" "vclamp"
abbrev frameOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.frameOriginal M "r4" "vlinalg_vector_norm" "vclamp"

theorem original_source : originalCode.surfaceBody = StageSources.originalStages[4]! := rfl

def candidateCode (rows : Nat) : ComputeKernel :=
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  let candidate_vclamp_ptr : RegionName := "candidate_vclamp"
  triton {
    r3_z = tl.arange($(rows))
    r3_value = tl.maximum(tl.load($(candidate_vlinalg_vector_norm_ptr) + r3_z, dtype=tl.bfloat16), tl.cast(0.0000001, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(rows)])
    tl.store($(candidate_vclamp_ptr) + r3_z, r3_value)
  }

theorem candidate_source : (candidateCode 4).surfaceBody = StageSources.candidateStages[3]! := rfl

def runCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α) :
    {t : State α // run M (candidateCode rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α)
    (bounds : RegionName → Nat) (input : rows ≤ bounds "candidate_vlinalg_vector_norm")
    (output : rows ≤ bounds "candidate_vclamp") :
    Safety.traceSafeList M bounds (candidateCode rows).surfaceBody s := by
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try have inRow := i.isLt
    first
    | exact Nat.zero_lt_of_lt output
    | exact Nat.zero_lt_of_lt input
    | exact i.isLt.trans_le output
    | exact i.isLt.trans_le input
    | refine Nat.lt_of_lt_of_le ?_ input
      omega

theorem frameCandidate {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vclamp" ∨ rows ≤ i) :
    (runCandidate M rows s).val.mem r i = s.mem r i := by
  simp only [runCandidate]
  exact DenseRoundtrip.dense_frame rows "candidate_vclamp" _ _ r i outside

#axiomsClean candidate_source
#axiomsClean safeCandidate
#axiomsClean frameCandidate

theorem row_clamp_agrees_regions {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer outputBuffer : RegionName) (rows : Nat)
    (s t : State α) (row : Fin rows)
    (loaded : s.mem inputBuffer 0 = t.mem "candidate_vlinalg_vector_norm" row.val) :
    (Original.runOriginal M stem inputBuffer outputBuffer s).val.mem outputBuffer 0 =
      (runCandidate M rows t).val.mem "candidate_vclamp" row.val := by
  simp only [Original.runOriginal, runCandidate, one_index, List.foldl_cons, List.foldl_nil, State.write_same]
  rw [PointwiseScratch.dense_at rows "candidate_vclamp" _ _ _ row.isLt]
  simp only [loaded]
  try rfl

#axiomsClean row_clamp_agrees_regions

abbrev row_clamp_agrees {α : Type} [Inhabited α] (M : Algebra α) :=
  row_clamp_agrees_regions M "r4" "vlinalg_vector_norm" "vclamp"

#axiomsClean row_clamp_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstClamp
