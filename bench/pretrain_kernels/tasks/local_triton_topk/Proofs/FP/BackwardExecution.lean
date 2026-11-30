import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.BackwardStep
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchBase

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem scatter_range {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (b : RegionName→Nat)
    (hi : 1048576≤b d.sortedIndex) (hg : 2048≤b "input1")
    (indices : SortIndex) (g : Gradient α) (cur : Nat) (inside : cur≤8) (s : State α)
    (ready : ScatterReady n s (computeScatter n M indices g cur))
    (idx : ∀ i : Fin 1048576, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 2048, (s.mem "input1" i.val).read .bf16=g i) :
    ∃ t, range M "r5_lane" cur 8 1 (scatterLoop n d) s=some t ∧
      Safety.rangeSafe M b "r5_lane" cur 8 1 (scatterLoop n d) s ∧
      ScatterReady n t (computeScatter n M indices g 8) ∧ t.mem=s.mem := by
  by_cases h : cur<8
  · let acc := computeScatter n M indices g cur
    let step := scatterStep n M d s acc cur ready
    have next : ScatterReady n step.val (computeScatter n M indices g (cur+1)) := by
      rw [scatter_succ]
      exact scatter_step_ready n M d s acc cur ready indices g idx grad
    have mem : step.val.mem=s.mem := scatter_step_memory n M d s acc cur ready
    obtain ⟨t,ran,safe,reg,frame⟩ := scatter_range n M d b hi hg indices g (cur+1) (by omega)
      step.val next (by rw [mem]; exact idx) (by rw [mem]; exact grad)
    refine ⟨t,?_,?_,reg,frame.trans mem⟩
    · rw [range.eq_1]
      simp [h,step.property,ran]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,h,if_true,step.property]
      exact ⟨scatter_step_safe n M d s acc cur ready b hi hg,safe⟩
  · have same : cur=8 := by omega
    subst cur
    refine ⟨s,?_,?_,ready,rfl⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 8-cur
decreasing_by omega

def scatterStore {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : ScatterReady n s acc) :
    {t : State α // run M (scatterTail n d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [scatterTail,backwardScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

theorem scatter_store_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : ScatterReady n s acc) (b : RegionName→Nat) (bound : n≤b d.scattered) :
    Safety.traceSafeList M b (scatterTail n d) s := by
  simp [scatterTail,backwardScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  intro i
  exact i.isLt.trans_le bound

theorem scatter_store_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : ScatterReady n s acc) (i : Fin n) :
    (scatterStore n M d s acc ready).val.mem d.scattered i.val=
      Cell.mk .bf16 (M.cast none .bf16 .bf16 (acc (i,PUnit.unit))) := by
  simp only [scatterStore]
  exact dense_at n d.scattered _ _ i.val i.isLt

theorem scatter_store_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : ScatterReady n s acc) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ d.scattered) (n ≤ i)) :
    (scatterStore n M d s acc ready).val.mem r i=s.mem r i := by
  simp only [scatterStore]
  exact dense_frame n d.scattered _ _ r i outside

#axiomsClean scatter_range
#axiomsClean scatter_store_safe
#axiomsClean scatter_store_cell
#axiomsClean scatter_store_frame
end
end VeriTile.Triton.FP.StableTopKScratch
