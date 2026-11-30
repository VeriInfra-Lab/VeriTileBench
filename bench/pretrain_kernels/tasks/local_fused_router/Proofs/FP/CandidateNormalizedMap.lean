import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.MapSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open StableTopKScratch (Trace Frames)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem fusedNormalized_read_0 (n : Nat) (fits : n≤1536) (j : Fin n) :
    ((((j.val / 6) % 256) * 6) + (j.val % 6)) < 1536 := by
  have inside:=j.isLt
  omega

theorem fusedNormalized_read_1 (n : Nat) (fits : n≤1536) (j : Fin n) :
    ((j.val / 6) % 256) < 256 := by
  have inside:=j.isLt
  omega

def fusedNormalizedRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (fusedNormalizedWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedNormalizedWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem fusedNormalized_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.normalized)
    (h0 : 1536≤b d.gathered)
    (h1 : 256≤b d.guardedTotal)
    : Safety.traceSafeList (model rest eq lt) b (fusedNormalizedWidth n d).surfaceBody s := by
  simp [fusedNormalizedWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (fusedNormalized_read_0 n fits j).trans_le h0)
    | (intro j; exact (fusedNormalized_read_1 n fits j).trans_le h1)

theorem fusedNormalized_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.normalized) (n ≤ i)) :
    (fusedNormalizedRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [fusedNormalizedRun]
  exact dense_frame n d.normalized _ _ r i outside

theorem fusedNormalized_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 1536 s t d.gathered e.gathered)
    (h1 : Agree 256 s t d.guardedTotal e.guardedTotal)
    : Agree n (fusedNormalizedRun n rest eq lt d s).val (fusedNormalizedRun n rest eq lt e t).val d.normalized e.normalized := by
  intro j
  simp only [fusedNormalizedRun]
  rw [dense_at n d.normalized _ _ j.val j.isLt,dense_at n e.normalized _ _ j.val j.isLt]
  have word0 : s.mem d.gathered ((((j.val / 6) % 256) * 6) + (j.val % 6))=
      t.mem e.gathered ((((j.val / 6) % 256) * 6) + (j.val % 6)) :=
    h0 ⟨_,fusedNormalized_read_0 n fits j⟩
  have word1 : s.mem d.guardedTotal ((j.val / 6) % 256)=
      t.mem e.guardedTotal ((j.val / 6) % 256) :=
    h1 ⟨_,fusedNormalized_read_1 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0,word1]

#axiomsClean fusedNormalized_safe
#axiomsClean fusedNormalized_agree

end
end VeriTile.Triton.FP.RouterScratch
