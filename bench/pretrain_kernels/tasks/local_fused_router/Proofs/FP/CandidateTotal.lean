import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.TotalSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def fusedTotalRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α) :
    {t : State α // run M (fusedTotalWidth n d).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedTotalWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  rfl

theorem fusedTotal_safe {α : Type} [Inhabited α] (n : Nat) (rows : n≤256)
    (M : Algebra α) (d : Scratch) (s : State α) (b : RegionName→Nat)
    (input : 1536≤b d.gathered) (out : n≤b d.total) :
    Safety.traceSafeList M b (fusedTotalWidth n d).surfaceBody s := by
  simp [fusedTotalWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod,integralFloorDiv]
  constructor
  · intro row lane
    exact (total_bound rows row lane).trans_le input
  · intro i
    exact i.isLt.trans_le out

theorem fusedTotal_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch)
    (s : State α) (r : RegionName) (i : Nat) (outside : Or (r ≠ d.total) (n ≤ i)) :
    (fusedTotalRun n M d s).val.mem r i=s.mem r i := by
  simp only [fusedTotalRun]
  exact dense_frame n d.total _ _ r i outside

theorem fusedTotal_agree {α : Type} [Inhabited α] (n : Nat) (rows : n≤256)
    (M : Algebra α) (d e : Scratch) (s t : State α) (words : Agree 1536 s t d.gathered e.gathered) :
    Agree n (fusedTotalRun n M d s).val (fusedTotalRun n M e t).val d.total e.total := by
  have input (row : Fin n) (lane : Fin 6) :
      s.mem d.gathered (row.val*6+lane.val)=t.mem e.gathered (row.val*6+lane.val) :=
    words ⟨_,total_bound rows row lane⟩
  intro j
  simp only [fusedTotalRun]
  rw [dense_at n d.total _ _ j.val j.isLt,dense_at n e.total _ _ j.val j.isLt]
  have loads :
      (fun i : TileIndex [n,6] => (s.mem d.gathered (i.1.val*6+i.2.1.val)).read .real) =
      (fun i : TileIndex [n,6] => (t.mem e.gathered (i.1.val*6+i.2.1.val)).read .real) := by
    funext i
    exact congrArg (Cell.read .real) (input i.1 i.2.1)
  simpa only [bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,id_eq] using
    congrArg (fun values : Values α .real [n,6] => Cell.mk .real
      (M.cast (some .fp32) .real .real (M.reduceSum (some .fp32) (shape := [n,6]) 1 Bool.false values (j,PUnit.unit)))) loads

#axiomsClean fusedTotal_safe
#axiomsClean fusedTotal_agree
end
end VeriTile.Triton.FP.RouterScratch
