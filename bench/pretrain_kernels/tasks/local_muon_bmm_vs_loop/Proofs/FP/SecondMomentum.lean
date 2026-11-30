import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.StageSources
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.SecondMomentum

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
  let vselect_scatter_ptr : RegionName := "vselect_scatter"
  let vlerp_1_ptr : RegionName := "vlerp_1"
  triton {
    r2_z = tl.arange($(width))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.bfloat16) + (tl.load($(vselect_scatter_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.bfloat16) - tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.bfloat16)) * 0.95)
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(width)])
    tl.store($(vlerp_1_ptr) + r2_z, r2_value)
  }

theorem original_source :
    (originalCode 32768).surfaceBody = StageSources.originalStages[2]! := rfl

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
    (input : 32768 ≤ bounds "input0") (predecessor : 32768 ≤ bounds "vselect_scatter")
    (output : width ≤ bounds "vlerp_1") :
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
      first | exact below.trans_le input | exact below.trans_le predecessor

theorem frameOriginal {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "vlerp_1" ∨ width ≤ i) :
    (runOriginal M width s).val.mem r i = s.mem r i := by
  simp only [runOriginal]
  exact DenseRoundtrip.dense_frame width "vlerp_1" _ _ r i outside

#axiomsClean original_source
#axiomsClean safeOriginal
#axiomsClean frameOriginal

def candidateCode (width : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vlerp_ptr : RegionName := "candidate_vlerp"
  let candidate_vlerp_1_ptr : RegionName := "candidate_vlerp_1"
  triton {
    r1_z = tl.arange($(width))
    r1_value = (tl.load($(input0_ptr) + ((((r1_z / $(32768)) % $(4)) * $(32768)) + (((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.bfloat16) + (tl.load($(candidate_vlerp_ptr) + ((((r1_z / $(32768)) % $(4)) * $(32768)) + (((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.bfloat16) - tl.load($(input0_ptr) + ((((r1_z / $(32768)) % $(4)) * $(32768)) + (((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.bfloat16)) * 0.95)
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(width)])
    tl.store($(candidate_vlerp_1_ptr) + r1_z, r1_value)
  }

theorem candidate_source :
    (candidateCode 131072).surfaceBody = StageSources.candidateStages[1]! := rfl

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
    (input : 131072 ≤ bounds "input0") (predecessor : 131072 ≤ bounds "candidate_vlerp")
    (output : width ≤ bounds "candidate_vlerp_1") :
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
      first | exact below.trans_le input | exact below.trans_le predecessor

theorem frameCandidate {α : Type} [Inhabited α] (M : Algebra α) (width : Nat) (s : State α)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vlerp_1" ∨ width ≤ i) :
    (runCandidate M width s).val.mem r i = s.mem r i := by
  simp only [runCandidate]
  exact DenseRoundtrip.dense_frame width "candidate_vlerp_1" _ _ r i outside

#axiomsClean candidate_source
#axiomsClean safeCandidate
#axiomsClean frameCandidate

theorem first_batch_agrees {α : Type} [Inhabited α] (M : Algebra α) (s t : State α)
    (n m i : Nat) (small : n ≤ 32768) (large : m ≤ 131072)
    (left : i < n) (right : i < m)
    (loaded : s.mem "input0" i = t.mem "input0" i)
    (momentum : (s.mem "vselect_scatter" i).read .bf16 = (t.mem "candidate_vlerp" i).read .bf16) :
    (runOriginal M n s).val.mem "vlerp_1" i = (runCandidate M m t).val.mem "candidate_vlerp_1" i := by
  have fitsLeft := left.trans_le small
  have fitsRight := right.trans_le large
  simp only [runOriginal, runCandidate]
  rw [PointwiseScratch.dense_at n "vlerp_1" _ _ _ left,
      PointwiseScratch.dense_at m "candidate_vlerp_1" _ _ _ right]
  dsimp only
  rw [in_matrix i fitsLeft, in_batch i fitsRight, loaded, momentum]

#axiomsClean first_batch_agrees

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.SecondMomentum
