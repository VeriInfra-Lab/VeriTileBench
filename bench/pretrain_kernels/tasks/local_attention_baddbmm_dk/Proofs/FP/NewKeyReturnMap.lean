import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradSource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NumericalModel
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices


theorem newKeyReturn_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 131072) % 2) * 131072) + (((j.val / 16384) % 8) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 262144 := by
  omega

def newKeyReturnRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (newKeyReturnWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [newKeyReturnWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem newKeyReturn_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "out") (read0 : 262144≤b "candidate_vsum_1") :
    Safety.traceSafeList (profile mla rest) b (newKeyReturnWidth n).surfaceBody s := by
  simp [newKeyReturnWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (newKeyReturn_bound_0 n j).trans_le read0)

theorem newKeyReturn_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (newKeyReturnRun n mla rest s).val.mem "out" j.val=Cell.mk .bf16 (((s.mem "candidate_vsum_1" ((((j.val / 131072) % 2) * 131072) + (((j.val / 16384) % 8) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16)) := by
  simp only [newKeyReturnRun]
  rw [dense_at n "out" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem newKeyReturn_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "out") (n ≤ i)) :
    (newKeyReturnRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [newKeyReturnRun]
  exact dense_frame n "out" _ _ r i outside

#axiomsClean newKeyReturn_safe
#axiomsClean newKeyReturn_cell

end
end VeriTile.Triton.FP.BaddbmmMask
