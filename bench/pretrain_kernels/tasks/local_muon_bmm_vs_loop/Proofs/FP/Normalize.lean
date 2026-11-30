import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Normalize

open VeriTile Triton FP FP.Structural

noncomputable section
set_option maxRecDepth 20000
set_option pp.maxSteps 2300
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

private theorem transposed_bound (i : Nat) :
    i % 256 * 128 + i / 256 % 128 < 32768 := by omega

private theorem batch_transposed_bound (i : Nat) :
    i / 32768 % 4 * 32768 + i % 256 * 128 + i / 256 % 128 < 131072 := by omega

namespace Original

def originalCode (stem : String) (inputBuffer scaleBuffer outputBuffer : RegionName) (width : Nat) : ComputeKernel :=
  muon_register_template ["r5_z" => stem ++ "_z", "r5_value" => stem ++ "_value"]
  (triton {
    r5_z = tl.arange($(width))
    r5_value = (tl.load($(inputBuffer) + (((r5_z % $(256)) * $(128)) + ((r5_z / $(256)) % $(128))), dtype=tl.bfloat16) / tl.load($(scaleBuffer) + $(0), dtype=tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(width)])
    tl.store($(outputBuffer) + r5_z, r5_value)
  })

def runOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer scaleBuffer outputBuffer : RegionName) (width : Nat) (s : State α) :
    {t : State α // run M (originalCode stem inputBuffer scaleBuffer outputBuffer width).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer scaleBuffer outputBuffer : RegionName) (width : Nat) (s : State α)
    (bounds : RegionName → Nat)
    (input : 32768 ≤ bounds inputBuffer) (scale : 1 ≤ bounds scaleBuffer)
    (output : width ≤ bounds outputBuffer) :
    Safety.traceSafeList M bounds (originalCode stem inputBuffer scaleBuffer outputBuffer width).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    first
    | exact Nat.zero_lt_of_lt scale
    | intro i
      have inside := i.isLt
      first
      | exact inside.trans_le output
      | refine Nat.lt_of_lt_of_le ?_ input
        first | exact transposed_bound i.val | exact batch_transposed_bound i.val
      | refine Nat.lt_of_lt_of_le ?_ scale
        omega

theorem frameOriginal {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer scaleBuffer outputBuffer : RegionName) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ outputBuffer ∨ width ≤ i) :
    (runOriginal M stem inputBuffer scaleBuffer outputBuffer width s).val.mem r i = s.mem r i := by
  simp only [runOriginal]
  exact DenseRoundtrip.dense_frame width outputBuffer _ _ r i outside

#axiomsClean safeOriginal
#axiomsClean frameOriginal

end Original

abbrev originalCode := Original.originalCode "r5" "vlerp_1" "vclamp" "vdiv"
abbrev runOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.runOriginal M "r5" "vlerp_1" "vclamp" "vdiv"
abbrev safeOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.safeOriginal M "r5" "vlerp_1" "vclamp" "vdiv"
abbrev frameOriginal {α : Type} [Inhabited α] (M : Algebra α) := Original.frameOriginal M "r5" "vlerp_1" "vclamp" "vdiv"

theorem original_source :
    (originalCode 32768).surfaceBody = StageSources.originalStages[5]! := rfl

def candidateCode (width : Nat) : ComputeKernel :=
  let candidate_vlerp_1_ptr : RegionName := "candidate_vlerp_1"
  let candidate_vclamp_ptr : RegionName := "candidate_vclamp"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r4_z = tl.arange($(width))
    r4_value = (tl.load($(candidate_vlerp_1_ptr) + ((((r4_z / $(32768)) % $(4)) * $(32768)) + ((r4_z % $(256)) * $(128)) + ((r4_z / $(256)) % $(128))), dtype=tl.bfloat16) / tl.load($(candidate_vclamp_ptr) + ((r4_z / $(32768)) % $(4)), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(width)])
    tl.store($(candidate_vdiv_ptr) + r4_z, r4_value)
  }

theorem candidate_source :
    (candidateCode 131072).surfaceBody = StageSources.candidateStages[4]! := rfl

def runCandidate {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α) :
    {t : State α // run M (candidateCode width).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeCandidate {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (bounds : RegionName → Nat)
    (input : 131072 ≤ bounds "candidate_vlerp_1") (scale : 4 ≤ bounds "candidate_vclamp")
    (output : width ≤ bounds "candidate_vdiv") :
    Safety.traceSafeList M bounds (candidateCode width).surfaceBody s := by
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    first
    | exact Nat.zero_lt_of_lt scale
    | intro i
      have inside := i.isLt
      first
      | exact inside.trans_le output
      | refine Nat.lt_of_lt_of_le ?_ input
        first | exact transposed_bound i.val | exact batch_transposed_bound i.val
      | refine Nat.lt_of_lt_of_le ?_ scale
        omega

theorem frameCandidate {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vdiv" ∨ width ≤ i) :
    (runCandidate M width s).val.mem r i = s.mem r i := by
  simp only [runCandidate]
  exact DenseRoundtrip.dense_frame width "candidate_vdiv" _ _ r i outside

#axiomsClean candidate_source
#axiomsClean safeCandidate
#axiomsClean frameCandidate

theorem slice_agrees_regions {α : Type} [Inhabited α] (M : Algebra α) (stem : String) (inputBuffer scaleBuffer outputBuffer : RegionName) (s t : State α)
    (n m i : Nat) (group : Fin 4) (left : i < n) (inside : i < 32768)
    (right : group.val * 32768 + i < m)
    (loaded : ∀ off < 32768,
      s.mem inputBuffer off = t.mem "candidate_vlerp_1" (group.val * 32768 + off))
    (sameClamp : s.mem scaleBuffer 0 = t.mem "candidate_vclamp" group.val) :
    (Original.runOriginal M stem inputBuffer scaleBuffer outputBuffer n s).val.mem outputBuffer i =
      (runCandidate M m t).val.mem "candidate_vdiv" (group.val * 32768 + i) := by
  have groupBound := group.isLt
  have batch : (group.val * 32768 + i) / 32768 % 4 = group.val := by omega
  have rows : (group.val * 32768 + i) % 256 = i % 256 := by omega
  have cols : (group.val * 32768 + i) / 256 % 128 = i / 256 % 128 := by omega
  have inputEq := loaded (i % 256 * 128 + i / 256 % 128) (transposed_bound i)
  simp only [Original.runOriginal, runCandidate]
  rw [PointwiseScratch.dense_at n outputBuffer _ _ _ left,
      PointwiseScratch.dense_at m "candidate_vdiv" _ _ _ right]
  try dsimp only
  simp only [batch, rows, cols, Nat.add_assoc, ← inputEq, ← sameClamp]
  try rfl

#axiomsClean slice_agrees_regions

abbrev slice_agrees {α : Type} [Inhabited α] (M : Algebra α) :=
  slice_agrees_regions M "r5" "vlerp_1" "vclamp" "vdiv"

#axiomsClean slice_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.Normalize
