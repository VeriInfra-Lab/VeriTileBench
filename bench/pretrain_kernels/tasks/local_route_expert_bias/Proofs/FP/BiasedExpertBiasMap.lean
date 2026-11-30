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

theorem biasedExpertBias_read_0 (n : Nat) (fits : n≤32768) (j : Fin n) :
    ((((j.val / 128) % 256) * 128) + (j.val % 128)) < 32768 := by
  have inside:=j.isLt
  omega

def biasedExpertBiasRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (biasedExpertBiasWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [biasedExpertBiasWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem biasedExpertBias_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.expertBias)
    (h0 : 32768≤b d.sigmoid)
    : Safety.traceSafeList (model rest eq lt) b (biasedExpertBiasWidth n d).surfaceBody s := by
  simp [biasedExpertBiasWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (biasedExpertBias_read_0 n fits j).trans_le h0)

theorem biasedExpertBias_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.expertBias) (n ≤ i)) :
    (biasedExpertBiasRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [biasedExpertBiasRun]
  exact dense_frame n d.expertBias _ _ r i outside

theorem biasedExpertBias_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 32768 s t d.sigmoid e.sigmoid)
    : Agree n (biasedExpertBiasRun n rest eq lt d s).val (biasedExpertBiasRun n rest eq lt e t).val d.expertBias e.expertBias := by
  intro j
  simp only [biasedExpertBiasRun]
  rw [dense_at n d.expertBias _ _ j.val j.isLt,dense_at n e.expertBias _ _ j.val j.isLt]
  have word0 : s.mem d.sigmoid ((((j.val / 128) % 256) * 128) + (j.val % 128))=
      t.mem e.sigmoid ((((j.val / 128) % 256) * 128) + (j.val % 128)) :=
    h0 ⟨_,biasedExpertBias_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean biasedExpertBias_safe
#axiomsClean biasedExpertBias_agree

end
end VeriTile.Triton.FP.RouterScratch
