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

theorem biasedWeighted_read_0 (n : Nat) (fits : n≤1536) (j : Fin n) :
    ((((j.val / 6) % 256) * 6) + (j.val % 6)) < 1536 := by
  have inside:=j.isLt
  omega

def biasedWeightedRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (biasedWeightedWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [biasedWeightedWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem biasedWeighted_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.weighted)
    (h0 : 1536≤b d.normalized)
    : Safety.traceSafeList (model rest eq lt) b (biasedWeightedWidth n d).surfaceBody s := by
  simp [biasedWeightedWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (biasedWeighted_read_0 n fits j).trans_le h0)

theorem biasedWeighted_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.weighted) (n ≤ i)) :
    (biasedWeightedRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [biasedWeightedRun]
  exact dense_frame n d.weighted _ _ r i outside

theorem biasedWeighted_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 1536 s t d.normalized e.normalized)
    : Agree n (biasedWeightedRun n rest eq lt d s).val (biasedWeightedRun n rest eq lt e t).val d.weighted e.weighted := by
  intro j
  simp only [biasedWeightedRun]
  rw [dense_at n d.weighted _ _ j.val j.isLt,dense_at n e.weighted _ _ j.val j.isLt]
  have word0 : s.mem d.normalized ((((j.val / 6) % 256) * 6) + (j.val % 6))=
      t.mem e.normalized ((((j.val / 6) % 256) * 6) + (j.val % 6)) :=
    h0 ⟨_,biasedWeighted_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean biasedWeighted_safe
#axiomsClean biasedWeighted_agree

end
end VeriTile.Triton.FP.RouterScratch
