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

theorem biasedIsnan_read_0 (n : Nat) (fits : n≤32768) (j : Fin n) :
    ((((j.val / 128) % 256) * 128) + (j.val % 128)) < 32768 := by
  have inside:=j.isLt
  omega

def biasedIsnanRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (biasedIsnanWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [biasedIsnanWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem biasedIsnan_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.isnan)
    (h0 : 32768≤b d.expertBias)
    : Safety.traceSafeList (model rest eq lt) b (biasedIsnanWidth n d).surfaceBody s := by
  simp [biasedIsnanWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (biasedIsnan_read_0 n fits j).trans_le h0)

theorem biasedIsnan_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.isnan) (n ≤ i)) :
    (biasedIsnanRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [biasedIsnanRun]
  exact dense_frame n d.isnan _ _ r i outside

theorem biasedIsnan_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 32768 s t d.expertBias e.expertBias)
    : Agree n (biasedIsnanRun n rest eq lt d s).val (biasedIsnanRun n rest eq lt e t).val d.isnan e.isnan := by
  intro j
  simp only [biasedIsnanRun]
  rw [dense_at n d.isnan _ _ j.val j.isLt,dense_at n e.isnan _ _ j.val j.isLt]
  have word0 : s.mem d.expertBias ((((j.val / 128) % 256) * 128) + (j.val % 128))=
      t.mem e.expertBias ((((j.val / 128) % 256) * 128) + (j.val % 128)) :=
    h0 ⟨_,biasedIsnan_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean biasedIsnan_safe
#axiomsClean biasedIsnan_agree

end
end VeriTile.Triton.FP.RouterScratch
