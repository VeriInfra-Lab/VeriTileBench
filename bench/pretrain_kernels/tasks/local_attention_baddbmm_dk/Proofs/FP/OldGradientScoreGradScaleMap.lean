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


theorem oldGradientScoreGradScale_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 262144) % 2) * 262144) + (((j.val / 16384) % 16) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128)) < 524288 := by
  omega

def oldGradientScoreGradScaleRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (oldGradientScoreGradScaleWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldGradientScoreGradScaleWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldGradientScoreGradScale_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vmul_1") (read0 : 524288≤b "vto_copy_3") :
    Safety.traceSafeList (profile mla rest) b (oldGradientScoreGradScaleWidth n).surfaceBody s := by
  simp [oldGradientScoreGradScaleWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (oldGradientScoreGradScale_bound_0 n j).trans_le read0)

theorem oldGradientScoreGradScale_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldGradientScoreGradScaleRun n mla rest s).val.mem "vmul_1" j.val=Cell.mk .bf16 ((profile mla rest).cast none .bf16 .bf16 ((profile mla rest).binary none .bf16 .mul ((s.mem "vto_copy_3" ((((j.val / 262144) % 2) * 262144) + (((j.val / 16384) % 16) * 16384) + (((j.val / 128) % 128) * 128) + (j.val % 128))).read .bf16) ((profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real 0.08838834764831845)))) := by
  simp only [oldGradientScoreGradScaleRun]
  rw [dense_at n "vmul_1" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv]
  all_goals rfl

theorem oldGradientScoreGradScale_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vmul_1") (n ≤ i)) :
    (oldGradientScoreGradScaleRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [oldGradientScoreGradScaleRun]
  exact dense_frame n "vmul_1" _ _ r i outside

#axiomsClean oldGradientScoreGradScale_safe
#axiomsClean oldGradientScoreGradScale_cell

end
end VeriTile.Triton.FP.BaddbmmMask
