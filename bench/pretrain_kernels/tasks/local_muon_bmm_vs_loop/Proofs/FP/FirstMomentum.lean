import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstMomentum

open VeriTile Triton FP FP.Structural

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices List.finRange

private theorem in_matrix (i : Nat) (h : i < 32768) :
    i / 128 % 256 * 128 + i % 128 = i := by omega

private theorem in_batch (i : Nat) (h : i < 131072) :
    i / 32768 % 4 * 32768 + i / 128 % 256 * 128 + i % 128 = i := by omega

def originalCode (width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vlerp_ptr : RegionName := "vlerp"
  triton {
    r0_z = tl.arange($(width))
    r0_value = (tl.cast(0.0, tl.bfloat16) + (tl.load($(input0_ptr) + ((((r0_z / $(128)) % $(256)) * $(128)) + (r0_z % $(128))), dtype=tl.bfloat16) - tl.cast(0.0, tl.bfloat16)) * 0.050000000000000044)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(width)])
    tl.store($(vlerp_ptr) + r0_z, r0_value)
  }

theorem original_source :
    (originalCode 32768).surfaceBody = StageSources.originalStages[0]! := rfl

def runOriginal {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α) :
    {t : State α // run M (originalCode width).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safeOriginal {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (bounds : RegionName → Nat) (fit : width ≤ 32768)
    (input : 32768 ≤ bounds "input0") (output : width ≤ bounds "vlerp") :
    Safety.traceSafeList M bounds (originalCode width).surfaceBody s := by
  simp [originalCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le output
    | have below := inside.trans_le fit
      rw [in_matrix i.val below]
      exact below.trans_le input

theorem frameOriginal {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vlerp" ∨ width ≤ i) :
    (runOriginal M width s).val.mem r i = s.mem r i := by
  simp only [runOriginal]
  exact DenseRoundtrip.dense_frame width "vlerp" _ _ r i outside

#axiomsClean original_source
#axiomsClean safeOriginal
#axiomsClean frameOriginal

def candidateCode (width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vlerp_ptr : RegionName := "candidate_vlerp"
  triton {
    r0_z = tl.arange($(width))
    r0_value = (tl.cast(0.0, tl.bfloat16) + (tl.load($(input0_ptr) + ((((r0_z / $(32768)) % $(4)) * $(32768)) + (((r0_z / $(128)) % $(256)) * $(128)) + (r0_z % $(128))), dtype=tl.bfloat16) - tl.cast(0.0, tl.bfloat16)) * 0.050000000000000044)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(width)])
    tl.store($(candidate_vlerp_ptr) + r0_z, r0_value)
  }

theorem candidate_source :
    (candidateCode 131072).surfaceBody = StageSources.candidateStages[0]! := rfl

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
    (bounds : RegionName → Nat) (fit : width ≤ 131072)
    (input : 131072 ≤ bounds "input0") (output : width ≤ bounds "candidate_vlerp") :
    Safety.traceSafeList M bounds (candidateCode width).surfaceBody s := by
  simp [candidateCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, State.scatter_regs,
    integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have inside := i.isLt
    first
    | exact inside.trans_le output
    | have below := inside.trans_le fit
      rw [in_batch i.val below]
      exact below.trans_le input

theorem frameCandidate {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vlerp" ∨ width ≤ i) :
    (runCandidate M width s).val.mem r i = s.mem r i := by
  simp only [runCandidate]
  exact DenseRoundtrip.dense_frame width "candidate_vlerp" _ _ r i outside

#axiomsClean candidate_source
#axiomsClean safeCandidate
#axiomsClean frameCandidate

theorem first_batch_agrees {α : Type} [Inhabited α] (M : Algebra α) (s t : State α)
    (n m i : Nat) (small : n ≤ 32768) (large : m ≤ 131072)
    (left : i < n) (right : i < m)
    (loaded : s.mem "input0" i = t.mem "input0" i) :
    (runOriginal M n s).val.mem "vlerp" i = (runCandidate M m t).val.mem "candidate_vlerp" i := by
  have fitsLeft := left.trans_le small
  have fitsRight := right.trans_le large
  simp only [runOriginal, runCandidate]
  rw [PointwiseScratch.dense_at n "vlerp" _ _ _ left,
      PointwiseScratch.dense_at m "candidate_vlerp" _ _ _ right]
  dsimp only
  rw [in_matrix i fitsLeft, in_batch i fitsRight, loaded]

#axiomsClean first_batch_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.FirstMomentum
