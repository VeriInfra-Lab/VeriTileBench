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


theorem oldMlaForwardMaskValue_bound_0 (n : Nat) (j : Fin n) : ((((j.val / 128) % 128) * 128) + (j.val % 128)) < 16384 := by
  omega

def oldMlaForwardMaskValueRun (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    {t : State Carrier // run (profile mla rest) (oldMlaForwardMaskValueWidth n).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [oldMlaForwardMaskValueWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem oldMlaForwardMaskValue_safe (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (b : RegionName→Nat) (output : n≤b "vmasked_fill") (read0 : 16384≤b "vtriu") :
    Safety.traceSafeList (profile mla rest) b (oldMlaForwardMaskValueWidth n).surfaceBody s := by
  simp [oldMlaForwardMaskValueWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLe,numericLt,natLe,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le output)
    | (intro j; exact (oldMlaForwardMaskValue_bound_0 n j).trans_le read0)

theorem oldMlaForwardMaskValue_cell (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    (oldMlaForwardMaskValueRun n mla rest s).val.mem "vmasked_fill" j.val=Cell.mk .bf16 ((profile mla rest).cast none .bf16 .bf16 (if ((s.mem "vtriu" ((((j.val / 128) % 128) * 128) + (j.val % 128))).read .bool) then (profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real (-338953138925153547590470800371487866880.0)) else (profile mla rest).cast none .real .bf16 ((profile mla rest).literal none .real 0))) := by
  simp only [oldMlaForwardMaskValueRun]
  rw [dense_at n "vmasked_fill" _ _ j.val j.isLt] <;>
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,integralMod,integralFloorDiv, show (0.0 : ℝ) = 0 by norm_num]
  all_goals rfl

theorem oldMlaForwardMaskValue_frame (n : Nat) (mla : Bool) (rest : Algebra Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vmasked_fill") (n ≤ i)) :
    (oldMlaForwardMaskValueRun n mla rest s).val.mem r i=s.mem r i := by
  simp only [oldMlaForwardMaskValueRun]
  exact dense_frame n "vmasked_fill" _ _ r i outside

#axiomsClean oldMlaForwardMaskValue_safe
#axiomsClean oldMlaForwardMaskValue_cell

end
end VeriTile.Triton.FP.BaddbmmMask
