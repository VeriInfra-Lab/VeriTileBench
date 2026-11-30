import bench.pretrain_kernels.tasks.local_route.Proofs.FP.MapSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open StableTopKScratch (Trace Frames)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem plainGuardedTotal_read_0 (n : Nat) (fits : n≤256) (j : Fin n) :
    j.val < 256 := by
  have inside:=j.isLt
  omega

def plainGuardedTotalRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (plainGuardedTotalWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [plainGuardedTotalWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem plainGuardedTotal_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤256)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.guardedTotal)
    (h0 : 256≤b d.total)
    : Safety.traceSafeList (model rest eq lt) b (plainGuardedTotalWidth n d).surfaceBody s := by
  simp [plainGuardedTotalWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (plainGuardedTotal_read_0 n fits j).trans_le h0)

theorem plainGuardedTotal_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.guardedTotal) (n ≤ i)) :
    (plainGuardedTotalRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [plainGuardedTotalRun]
  exact dense_frame n d.guardedTotal _ _ r i outside

theorem plainGuardedTotal_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤256)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 256 s t d.total e.total)
    : Agree n (plainGuardedTotalRun n rest eq lt d s).val (plainGuardedTotalRun n rest eq lt e t).val d.guardedTotal e.guardedTotal := by
  intro j
  simp only [plainGuardedTotalRun]
  rw [dense_at n d.guardedTotal _ _ j.val j.isLt,dense_at n e.guardedTotal _ _ j.val j.isLt]
  have word0 : s.mem d.total (j.val)=
      t.mem e.total (j.val) :=
    h0 ⟨_,plainGuardedTotal_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean plainGuardedTotal_safe
#axiomsClean plainGuardedTotal_agree

end
end VeriTile.Triton.FP.RouterScratch
