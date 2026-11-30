import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase
import bench.support.FP.DenseTile

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 10000

namespace TiledDot

def offset (shape : TileShape) (group : Nat) (i : TileIndex shape) : Nat :=
  group*shape.product + shape.linearIndex i

theorem offset_injective (shape : TileShape) (group : Nat) : Function.Injective (offset shape group) := by
  intro i j same
  apply DenseTile.linearIndex_injective shape
  exact Nat.add_left_cancel same

theorem offset_start (shape : TileShape) (group : Nat) (i : TileIndex shape) :
    group*shape.product ≤ offset shape group i := Nat.le_add_right _ _

theorem offset_lt (shape : TileShape) (group limit : Nat) (below : group<limit) (i : TileIndex shape) :
    offset shape group i < limit*shape.product := by
  have iBound := TileShape.linearIndex_lt shape i
  have inner : offset shape group i < (group+1)*shape.product := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_lt_add_left iBound _
  exact inner.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt below))

theorem write_frame (shape : TileShape) (group : Nat) (target : RegionName)
    (values : TileIndex shape→Cell Carrier) (s : State Carrier) (r : RegionName) (i : Nat)
    (outside : r ≠ target ∨ i < group * shape.product ∨ (group + 1) * shape.product ≤ i) :
    (shape.allIndices.foldl (fun t j=>t.write target (offset shape group j) (values j)) s).mem r i=s.mem r i := by
  apply State.scatter_frame
  rcases outside with h | h | h
  · exact Or.inl h
  · exact Or.inr (fun j _ eq=>(Nat.not_lt_of_ge (offset_start shape group j)) (eq ▸ h))
  · exact Or.inr (fun j _ eq=>(Nat.not_lt_of_ge h) (eq.symm ▸ offset_lt shape group (group+1) (by omega) j))

structure Axes (rows cols depth : Nat) (r c l : RegName) (s : State Carrier) : Prop where
  row : s.regs .nat [rows] r=some (fun i=>i.1.val)
  col : s.regs .nat [cols] c=some (fun i=>i.1.val)
  lane : s.regs .nat [depth] l=some (fun i=>i.1.val)

def OutsideGroups (shape : TileShape) (target : RegionName) (first stop : Nat) (r : RegionName) (o : Nat) : Prop :=
  Or (r ≠ target) (Or (o < first*shape.product) (stop*shape.product ≤ o))

def GroupFrame (shape : TileShape) (target : RegionName) (first stop : Nat) (s t : State Carrier) : Prop :=
  ∀ r o, OutsideGroups shape target first stop r o → t.mem r o=s.mem r o

theorem outside_first (shape : TileShape) (target : RegionName) (first stop : Nat) (more : first<stop) (r : RegionName) (o : Nat)
    (outside : OutsideGroups shape target first stop r o) :
    OutsideGroups shape target first (first+1) r o := by
  rcases outside with rNe|before|after
  · exact Or.inl rNe
  · exact Or.inr (Or.inl before)
  · exact Or.inr (Or.inr ((Nat.mul_le_mul_right shape.product (Nat.succ_le_of_lt more)).trans after))

theorem outside_rest (shape : TileShape) (target : RegionName) (first stop : Nat) (r : RegionName) (o : Nat)
    (outside : OutsideGroups shape target first stop r o) :
    OutsideGroups shape target (first+1) stop r o := by
  rcases outside with rNe|before|after
  · exact Or.inl rNe
  · exact Or.inr (Or.inl (before.trans_le (Nat.mul_le_mul_right shape.product (Nat.le_succ first))))
  · exact Or.inr (Or.inr after)

theorem group_range (shape : TileShape) (M : Algebra Carrier) (b : RegionName→Nat) (loopReg : RegName)
    (body : List ComputeStmt) (limit : Nat) (target : RegionName)
    (expected : Nat → TileIndex shape → Cell Carrier) (invariant : State Carrier→Prop)
    (stepper : ∀ cur s, cur<limit → invariant s →
      ∃ u, run M body (s.setReg loopReg .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M b body (s.setReg loopReg .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame shape target cur (cur+1) s u ∧
        ∀ i, u.mem target (offset shape cur i)=expected cur i)
    (cur : Nat) (inside : cur≤limit) (s : State Carrier) (ok : invariant s) :
    ∃ t, range M loopReg cur limit 1 body s=some t ∧
      Safety.rangeSafe M b loopReg cur limit 1 body s ∧ invariant t ∧
      GroupFrame shape target cur limit s t ∧
      ∀ pos, cur≤pos → pos<limit → ∀ i, t.mem target (offset shape pos i)=expected pos i := by
  by_cases h : cur<limit
  · obtain ⟨u,ran,safe,inv,one,word⟩ := stepper cur s h ok
    obtain ⟨t,tail,tailSafe,done,future,words⟩ :=
      group_range shape M b loopReg body limit target expected invariant stepper (cur+1) (by omega) u inv
    refine ⟨t,?_,?_,done,?_,?_⟩
    · rw [range.eq_1]
      simp [h,ran,tail]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,h,if_true,ran]
      exact ⟨safe,tailSafe⟩
    · intro r o outside
      exact (future r o (outside_rest shape target cur limit r o outside)).trans
        (one r o (outside_first shape target cur limit h r o outside))
    · intro pos lower upper i
      rcases Nat.eq_or_lt_of_le lower with same|later
      · subst pos
        have inTile : offset shape cur i < (cur+1)*shape.product := offset_lt shape cur (cur+1) (by omega) i
        rw [future target (offset shape cur i) (Or.inr (Or.inl inTile))]
        exact word i
      · exact words pos (by omega) upper i
  · obtain rfl : cur=limit := by omega
    refine ⟨s,?_,?_,ok,fun _ _ _=>rfl,?_⟩
    · rw [range.eq_1]
      simp
    · rw [Safety.rangeSafe.eq_1]
      simp
    · intro pos lo hi
      omega
termination_by limit-cur
decreasing_by omega

#axiomsClean offset_injective
#axiomsClean write_frame
#axiomsClean group_range
end TiledDot
end
end VeriTile.Triton.FP.BaddbmmMask
