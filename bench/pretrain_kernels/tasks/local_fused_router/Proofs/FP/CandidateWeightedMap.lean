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

theorem fusedWeighted_read_0 (n : Nat) (fits : n≤1536) (j : Fin n) :
    ((((j.val / 6) % 256) * 6) + (j.val % 6)) < 1536 := by
  have inside:=j.isLt
  omega

def fusedWeightedRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (fusedWeightedWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedWeightedWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem fusedWeighted_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b d.weighted)
    (h0 : 1536≤b d.normalized)
    : Safety.traceSafeList (model rest eq lt) b (fusedWeightedWidth n d).surfaceBody s := by
  simp [fusedWeightedWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (fusedWeighted_read_0 n fits j).trans_le h0)

theorem fusedWeighted_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.weighted) (n ≤ i)) :
    (fusedWeightedRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [fusedWeightedRun]
  exact dense_frame n d.weighted _ _ r i outside

theorem fusedWeighted_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤1536)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 1536 s t d.normalized e.normalized)
    : Agree n (fusedWeightedRun n rest eq lt d s).val (fusedWeightedRun n rest eq lt e t).val d.weighted e.weighted := by
  intro j
  simp only [fusedWeightedRun]
  rw [dense_at n d.weighted _ _ j.val j.isLt,dense_at n e.weighted _ _ j.val j.isLt]
  have word0 : s.mem d.normalized ((((j.val / 6) % 256) * 6) + (j.val % 6))=
      t.mem e.normalized ((((j.val / 6) % 256) * 6) + (j.val % 6)) :=
    h0 ⟨_,fusedWeighted_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean fusedWeighted_safe
#axiomsClean fusedWeighted_agree

end
end VeriTile.Triton.FP.RouterScratch
