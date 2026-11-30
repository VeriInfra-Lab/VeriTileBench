import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.DotBase

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 10000

def OutsideGroups (target : RegionName) (first stop : Nat) (r : RegionName) (o : Nat) : Prop :=
  Or (r ≠ target) (Or (o < first*16384) (stop*16384 ≤ o))

def GroupFrame (target : RegionName) (first stop : Nat) (s t : State Carrier) : Prop :=
  ∀ r o, OutsideGroups target first stop r o → t.mem r o=s.mem r o

theorem outside_first (target : RegionName) (first stop : Nat) (more : first<stop) (r : RegionName) (o : Nat)
    (outside : OutsideGroups target first stop r o) :
    OutsideGroups target first (first+1) r o := by
  rcases outside with rNe|before|after
  · exact Or.inl rNe
  · exact Or.inr (Or.inl before)
  · exact Or.inr (Or.inr ((Nat.mul_le_mul_right 16384 (Nat.succ_le_of_lt more)).trans after))

theorem outside_rest (target : RegionName) (first stop : Nat) (r : RegionName) (o : Nat)
    (outside : OutsideGroups target first stop r o) :
    OutsideGroups target (first+1) stop r o := by
  rcases outside with rNe|before|after
  · exact Or.inl rNe
  · exact Or.inr (Or.inl (before.trans_le (Nat.mul_le_mul_right 16384 (Nat.le_succ first))))
  · exact Or.inr (Or.inr after)

theorem group_range (M : Algebra Carrier) (b : RegionName→Nat) (loopReg : RegName)
    (body : List ComputeStmt) (limit : Nat) (target : RegionName)
    (expected : Nat → TileIndex [128,128] → Cell Carrier) (invariant : State Carrier→Prop)
    (stepper : ∀ cur s, cur<limit → invariant s →
      ∃ u, run M body (s.setReg loopReg .nat [] (fun _=>cur))=some u ∧
        Safety.traceSafeList M b body (s.setReg loopReg .nat [] (fun _=>cur)) ∧
        invariant u ∧ GroupFrame target cur (cur+1) s u ∧
        ∀ i, u.mem target (dotOffset cur i)=expected cur i)
    (cur : Nat) (inside : cur≤limit) (s : State Carrier) (ok : invariant s) :
    ∃ t, range M loopReg cur limit 1 body s=some t ∧
      Safety.rangeSafe M b loopReg cur limit 1 body s ∧ invariant t ∧
      GroupFrame target cur limit s t ∧
      ∀ pos, cur≤pos → pos<limit → ∀ i, t.mem target (dotOffset pos i)=expected pos i := by
  by_cases h : cur<limit
  · obtain ⟨u,ran,safe,inv,one,word⟩ := stepper cur s h ok
    obtain ⟨t,tail,tailSafe,done,future,words⟩ :=
      group_range M b loopReg body limit target expected invariant stepper (cur+1) (by omega) u inv
    refine ⟨t,?_,?_,done,?_,?_⟩
    · rw [range.eq_1]
      simp [h,ran,tail]
    · rw [Safety.rangeSafe.eq_1]
      simp only [Nat.one_ne_zero,if_false,h,if_true,ran]
      exact ⟨safe,tailSafe⟩
    · intro r o outside
      exact (future r o (outside_rest target cur limit r o outside)).trans
        (one r o (outside_first target cur limit h r o outside))
    · intro pos lower upper i
      rcases Nat.eq_or_lt_of_le lower with same|later
      · subst pos
        have offset : dotOffset cur i < (cur+1)*16384 := dot_offset_lt cur (cur+1) (by omega) i
        rw [future target (dotOffset cur i) (Or.inr (Or.inl offset))]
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

#axiomsClean group_range
end
end VeriTile.Triton.FP.BaddbmmMask
