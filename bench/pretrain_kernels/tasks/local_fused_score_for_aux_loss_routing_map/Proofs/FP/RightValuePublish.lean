import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.SortSource
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightValueIteration
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.SortPublishBase
import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.RightPublishSource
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

theorem auxRightValue_tail_code (d : Scratch) : auxRightValueCutTail d=auxRightValueTailCode 32768 d := rfl
def auxRightValueStored {α : Type} {n : Nat} (M : Algebra α) (values : Clean α) (count : Values α .int [n])
    (i : Fin n) : α :=
  M.cast (some .fp32) .real .real (values ⟨countAddress i.val (count (i,PUnit.unit)),count_bound _ _⟩)

def auxRightValueTailRun {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxRightValueRanks auxRightValueCuts s count) :
    {t : State α // run M (auxRightValueTailCode n d) s=some t} := by
  have hz := h.z
  have hc := h.count
  dsimp [auxRightValueRanks,auxRightValueCuts] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [auxRightValueTailCode,auxRightValueTailProgram,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem auxRightValueTailSafe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxRightValueRanks auxRightValueCuts s count)
    (b : RegionName→Nat) (read : 32768≤b d.clean) (stored : n≤b d.sortedValue) :
    Safety.traceSafeList M b (auxRightValueTailCode n d) s := by
  have hz := h.z
  have hc := h.count
  dsimp [auxRightValueRanks,auxRightValueCuts] at hz hc
  simp [auxRightValueTailCode,auxRightValueTailProgram,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,
    Safety.maskActive,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  constructor
  · intro i
    exact (count_bound i.val (count (i,PUnit.unit))).trans_le read
  · intro i
    exact i.isLt.trans_le stored

theorem auxRightValueTailCell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxRightValueRanks auxRightValueCuts s count)
    (loads : M.fp32Load=id)
    (values : Clean α) (read : ∀ i : Fin 32768, (s.mem d.clean i.val).read .real=values i)
    (i : Fin n) :
    (auxRightValueTailRun n M d s count h).val.mem d.sortedValue i.val=
      Cell.mk .real (auxRightValueStored M values count i) := by
  simp only [auxRightValueTailRun]
  rw [dense_at n d.sortedValue _ _ i.val i.isLt]
  have get := read ⟨countAddress i.val (count (i,PUnit.unit)),count_bound _ _⟩
  simp only [countAddress,readIndex,integralMod] at get
  simp only [auxRightValueStored,countAddress,readIndex,ofFloat,toFloat,bop,Broadcast.leftIndex,
    Broadcast.rightIndex,integralMod,id_eq,get,loads]

theorem auxRightValueTailFrame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (count : Values α .int [n]) (h : TailReady n auxRightValueRanks auxRightValueCuts s count)
    (r : RegionName) (i : Nat) (outside : Or (r ≠ d.sortedValue) (n ≤ i)) :
    (auxRightValueTailRun n M d s count h).val.mem r i=s.mem r i := by
  simp only [auxRightValueTailRun]
  exact dense_frame n d.sortedValue _ _ r i outside

#axiomsClean auxRightValueTailSafe
#axiomsClean auxRightValueTailCell
end
end VeriTile.Triton.FP.RouterScratch
