import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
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


theorem oldMlaForwardScale_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 131072 := by
  omega

def oldMlaForwardScaleRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (oldMlaForwardScaleWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardScaleWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldMlaForwardScale_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vmul") (read0 : 131072≤b "vbmm") :
    Safety.traceSafeList (profile mla rest) b (oldMlaForwardScaleWidth n).surfaceBody s := by
  simp [oldMlaForwardScaleWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (oldMlaForwardScale_bound_0 n j).trans_le read0)

theorem oldMlaForwardScale_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldMlaForwardScaleRun n mla rest s).val.mem "vmul" j.val=Cell.mk .bf16 ((profile mla rest).cast none .bf16 .bf16 ((profile mla rest).binary none .bf16 .mul ((s.mem "vbmm" ((((j.val / 65536) % 2) * 65536) + (((j.val / 16384) % 4) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real 0.07216878364870322)))) := by
  simp only [oldMlaForwardScaleRun]
  rw [dense_at n "vmul" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem oldMlaForwardScale_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vmul") (n ≤ i)) :
    (oldMlaForwardScaleRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [oldMlaForwardScaleRun]
  exact dense_frame n "vmul" _ _ r i outside

#axiomsClean oldMlaForwardScale_safe
#axiomsClean oldMlaForwardScale_cell

end
end VeriTile.Triton.FP.BaddbmmMask
