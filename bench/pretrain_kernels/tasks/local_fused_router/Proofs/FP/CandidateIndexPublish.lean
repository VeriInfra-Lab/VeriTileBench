import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateIndexIteration
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.SortPublishBase
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.SortPublishSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

theorem fusedIndex_tail_code (d : Scratch) : fusedIndexCutTail d=fusedIndexTailCode 32768 d := rfl

def fusedIndexTailRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n fusedIndexRanks fusedIndexCuts s count) :
    {t : State α // run M (fusedIndexTailCode n d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [fusedIndexRanks,fusedIndexCuts] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [fusedIndexTailCode,fusedIndexTailProgram,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem fusedIndexTailSafe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n fusedIndexRanks fusedIndexCuts s count)
    (b : RegionName→Nat) (stored : n≤b d.sortedIndex) :
    Safety.traceSafeList M b (fusedIndexTailCode n d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [fusedIndexRanks,fusedIndexCuts] at hz hc
  simp [fusedIndexTailCode,fusedIndexTailProgram,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  intro i
  exact i.isLt.trans_le stored

theorem fusedIndexTailCell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n fusedIndexRanks fusedIndexCuts s count) (i : Fin n) :
    (fusedIndexTailRun n M d s count h).val.mem d.sortedIndex i.val=Cell.mk .int (count (i,PUnit.unit)) := by
  simp only [fusedIndexTailRun]
  exact dense_at n d.sortedIndex _ _ i.val i.isLt

theorem fusedIndexTailFrame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n fusedIndexRanks fusedIndexCuts s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.sortedIndex) (n ≤ i)) :
    (fusedIndexTailRun n M d s count h).val.mem r i=s.mem r i := by
  simp only [fusedIndexTailRun]
  exact dense_frame n d.sortedIndex _ _ r i outside

#axiomsClean fusedIndexTailSafe
#axiomsClean fusedIndexTailCell
end
end VeriTile.Triton.FP.RouterScratch
