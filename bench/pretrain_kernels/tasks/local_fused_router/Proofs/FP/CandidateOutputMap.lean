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

theorem fusedOutput_read_0 (n : Nat) (fits : n≤32768) (j : Fin n) :
    ((((j.val / 128) % 256) * 128) + (j.val % 128)) < 32768 := by
  have inside:=j.isLt
  omega

def fusedOutputRun {α : Type} [Inhabited α] (n : Nat) (rest : Algebra α) (eq lt : α→α→Bool)
    (d : Scratch) (s : State α) :
    {t : State α // run (model rest eq lt) (fusedOutputWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedOutputWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,comparison_eq,
    integralMod,integralFloorDiv]
  rfl

theorem fusedOutput_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (b : RegionName→Nat) (out : n≤b "out")
    (h0 : 32768≤b d.scattered)
    : Safety.traceSafeList (model rest eq lt) b (fusedOutputWidth n d).surfaceBody s := by
  simp [fusedOutputWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,natLt,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    comparison_eq,integralMod,integralFloorDiv]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro j; exact j.isLt.trans_le out)
    | (intro j; exact (fusedOutput_read_0 n fits j).trans_le h0)

theorem fusedOutput_frame {α : Type} [Inhabited α] (n : Nat)
    (rest : Algebra α) (eq lt : α→α→Bool) (d : Scratch) (s : State α)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ "out") (n ≤ i)) :
    (fusedOutputRun n rest eq lt d s).val.mem r i=s.mem r i := by
  simp only [fusedOutputRun]
  exact dense_frame n "out" _ _ r i outside

theorem fusedOutput_agree {α : Type} [Inhabited α] (n : Nat) (fits : n≤32768)
    (rest : Algebra α) (eq lt : α→α→Bool) (d e : Scratch) (s t : State α)
    (h0 : Agree 32768 s t d.scattered e.scattered)
    : Agree n (fusedOutputRun n rest eq lt d s).val (fusedOutputRun n rest eq lt e t).val "out" "out" := by
  intro j
  simp only [fusedOutputRun]
  rw [dense_at n "out" _ _ j.val j.isLt,dense_at n "out" _ _ j.val j.isLt]
  have word0 : s.mem d.scattered ((((j.val / 128) % 256) * 128) + (j.val % 128))=
      t.mem e.scattered ((((j.val / 128) % 256) * 128) + (j.val % 128)) :=
    h0 ⟨_,fusedOutput_read_0 n fits j⟩
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,word0]

#axiomsClean fusedOutput_safe
#axiomsClean fusedOutput_agree

end
end VeriTile.Triton.FP.RouterScratch
