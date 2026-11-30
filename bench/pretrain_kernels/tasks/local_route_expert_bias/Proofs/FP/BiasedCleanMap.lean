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

theorem biasedClean_read_0 (n : Nat) (fits : n≤32768) (j : Fin n) :
    ((((j.val / 128) % 256) * 128) + (j.val % 128)) < 32768 := by
  have inside:=j.isLt
  omega

theorem biasedClean_read_1 (n : Nat) (fits : n≤32768) (j : Fin n) :
    0 < 1 := by
  have inside:=j.isLt
  omega

theorem biasedClean_read_2 (n : Nat) (fits : n≤32768) (j : Fin n) :
    ((((j.val / 128) % 256) * 128) + (j.val % 128)) < 32768 := by
  have inside:=j.isLt
  omega

def biasedCleanRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (biasedCleanWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [biasedCleanWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem biasedClean_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.clean)
    (h0 : 32768≤b d.isnan)
    (h1 : 1≤b d.nan)
    (h2 : 32768≤b d.expertBias)
    : Safety.traceSafeList (model rest eq lt) b (biasedCleanWidth n d).surfaceBody s := by
  simp [biasedCleanWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (biasedClean_read_0 n fits j).trans_le h0)
    | exact h1
    | (intro j; exact (biasedClean_read_2 n fits j).trans_le h2)

theorem biasedClean_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.clean) (n ≤ i)) :
    (biasedCleanRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [biasedCleanRun]
  exact dense_frame n d.clean _ _ r i outside

theorem biasedClean_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 32768 s t d.isnan e.isnan)
    (h1 : Agree 1 s t d.nan e.nan)
    (h2 : Agree 32768 s t d.expertBias e.expertBias)
    : Agree n (biasedCleanRun n rest eq lt d s).val (biasedCleanRun n rest eq lt e t).val d.clean e.clean := by
  intro j
  simp only [biasedCleanRun]
  rw [dense_at n d.clean _ _ j.val j.isLt,dense_at n e.clean _ _ j.val j.isLt]
  have word0 : s.mem d.isnan ((((j.val / 128) % 256) * 128) + (j.val % 128))=
      t.mem e.isnan ((((j.val / 128) % 256) * 128) + (j.val % 128)) :=
    h0 ⟨_,biasedClean_read_0 n fits j⟩
  have word1 : s.mem d.nan 0=
      t.mem e.nan 0 :=
    h1 ⟨_,biasedClean_read_1 n fits j⟩
  have word2 : s.mem d.expertBias ((((j.val / 128) % 256) * 128) + (j.val % 128))=
      t.mem e.expertBias ((((j.val / 128) % 256) * 128) + (j.val % 128)) :=
    h2 ⟨_,biasedClean_read_2 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0,word1,word2]

#axiomsClean biasedClean_safe
#axiomsClean biasedClean_agree

end
end VeriTile.Triton.FP.RouterScratch
