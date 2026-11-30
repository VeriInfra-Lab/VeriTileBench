import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftIndexIteration
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.SortPublishBase
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.LeftPublishSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] TileShape.allIndices

theorem auxLeftIndex_tail_code (d : Scratch) : auxLeftIndexCutTail d=auxLeftIndexTailCode 32768 d := rfl

def auxLeftIndexTailRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxLeftIndexRanks auxLeftIndexCuts s count) :
    {t : State α // run M (auxLeftIndexTailCode n d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [auxLeftIndexRanks,auxLeftIndexCuts] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [auxLeftIndexTailCode,auxLeftIndexTailProgram,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem auxLeftIndexTailSafe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxLeftIndexRanks auxLeftIndexCuts s count)
    (b : RegionName→Nat) (stored : n≤b d.sortedIndex) :
    Safety.traceSafeList M b (auxLeftIndexTailCode n d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [auxLeftIndexRanks,auxLeftIndexCuts] at hz hc
  simp [auxLeftIndexTailCode,auxLeftIndexTailProgram,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  intro i
  exact i.isLt.trans_le stored

theorem auxLeftIndexTailCell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxLeftIndexRanks auxLeftIndexCuts s count) (i : Fin n) :
    (auxLeftIndexTailRun n M d s count h).val.mem d.sortedIndex i.val=Cell.mk .int (count (i,PUnit.unit)) := by
  simp only [auxLeftIndexTailRun]
  exact dense_at n d.sortedIndex _ _ i.val i.isLt

theorem auxLeftIndexTailFrame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxLeftIndexRanks auxLeftIndexCuts s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.sortedIndex) (n ≤ i)) :
    (auxLeftIndexTailRun n M d s count h).val.mem r i=s.mem r i := by
  simp only [auxLeftIndexTailRun]
  exact dense_frame n d.sortedIndex _ _ r i outside

#axiomsClean auxLeftIndexTailSafe
#axiomsClean auxLeftIndexTailCell
end
end VeriTile.Triton.FP.RouterScratch
