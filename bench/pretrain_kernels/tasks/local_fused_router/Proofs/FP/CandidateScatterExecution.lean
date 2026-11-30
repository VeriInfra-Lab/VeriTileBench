import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateScatterStep
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.RouterScratch
open FusedRoute.Exact
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem fusedScatter_range {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (b : RegionName→Nat)
    (hi : 32768≤b d.sortedIndex) (hg : 1536≤b d.weighted)
    (indices : SortIndex) (g : Gradient α) (cur : Nat) (inside : cur≤6) (s : State α)
    (ready : FusedScatterReady n s (computeScatter n M indices g cur))
    (idx : ∀ i : Fin 32768, (s.mem d.sortedIndex i.val).read .int=indices i)
    (grad : ∀ i : Fin 1536, (s.mem d.weighted i.val).read .real=g i) :
    ∃ t, range M "r8_lane" cur 6 1 (fusedScatterLoop n d) s=some t ∧
      Safety.rangeSafe M b "r8_lane" cur 6 1 (fusedScatterLoop n d) s ∧
      FusedScatterReady n t (computeScatter n M indices g 6) ∧ t.mem=s.mem := by
  by_cases h : cur<6
  · let acc := computeScatter n M indices g cur
    let step := fusedScatterStep n M d s acc cur ready
    have next : FusedScatterReady n step.val (computeScatter n M indices g (cur+1)) := by
      rw [scatter_succ]
      exact fusedScatter_step_ready n M d s acc cur ready indices g idx grad
    have mem : step.val.mem=s.mem := fusedScatter_step_memory n M d s acc cur ready
    obtain ⟨t,ran,safe,reg,frame⟩ := fusedScatter_range n M d b hi hg indices g (cur+1) (by omega)
      step.val next (by rw [mem]; exact idx) (by rw [mem]; exact grad)
    refine ⟨t,?_,?_,reg,frame.trans mem⟩
    · rw [range.eq_1]
      simp [h,step.property,ran]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,h,if_true,step.property]
      exact ⟨fusedScatter_step_safe n M d s acc cur ready b hi hg,safe⟩
  · have same : cur=6 := by omega
    subst cur
    refine ⟨s,?_,?_,ready,rfl⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
termination_by 6-cur
decreasing_by omega

def fusedScatterStore {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : FusedScatterReady n s acc) :
    {t : State α // run M (fusedScatterTail n d) s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [fusedScatterTail,fusedScatterWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,
    Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  rfl

theorem fusedScatter_store_safe {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : FusedScatterReady n s acc) (b : RegionName→Nat) (bound : n≤b d.scattered) :
    Safety.traceSafeList M b (fusedScatterTail n d) s := by
  simp [fusedScatterTail,fusedScatterWidth,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,
    Safety.safeCompute,Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,numeric,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,ready.lanes,ready.accum]
  intro i
  exact i.isLt.trans_le bound

theorem fusedScatter_store_cell {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : FusedScatterReady n s acc) (i : Fin n) :
    (fusedScatterStore n M d s acc ready).val.mem d.scattered i.val=
      Cell.mk .real (M.cast (some .fp32) .real .real (acc (i,PUnit.unit))) := by
  simp only [fusedScatterStore]
  exact dense_at n d.scattered _ _ i.val i.isLt

theorem fusedScatter_store_frame {α : Type} [Inhabited α] (n : Nat) (M : Algebra α) (d : Scratch) (s : State α)
    (acc : ScatterValues α n) (ready : FusedScatterReady n s acc) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ d.scattered) (n ≤ i)) :
    (fusedScatterStore n M d s acc ready).val.mem r i=s.mem r i := by
  simp only [fusedScatterStore]
  exact dense_frame n d.scattered _ _ r i outside

#axiomsClean fusedScatter_range
#axiomsClean fusedScatter_store_safe
#axiomsClean fusedScatter_store_cell
#axiomsClean fusedScatter_store_frame
end
end VeriTile.Triton.FP.RouterScratch
