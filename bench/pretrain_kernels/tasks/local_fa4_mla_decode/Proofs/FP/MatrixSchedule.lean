import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (verifyWritingLoop)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame GroupFrame)
noncomputable section

theorem first_row_after_grouped (M : Algebra Word) (b : RegionName→Nat)
    (var : RegName) (limit width : Nat) (positive : 0 < limit) (lanes : Nat) (within : lanes ≤ width)
    (body : List ComputeStmt) (out : RegionName) (value : Cell Word)
    (axes : State Word → Prop) (base s : State Word) (ready : axes s) (init : MatrixFrame out base s)
    (each : ∀ g a, g < limit → axes a →
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ axes t ∧ GroupFrame out width g a t ∧
        (g=0 → MatrixFrame out base a → (∀ j : Fin lanes, t.mem out j.val=value))) :
    ∃ t, Trace M b [.forRangeDyn var (.constNat 0) (.constNat limit) (.constNat 1) body] s t ∧
      MatrixFrame out base t ∧ (∀ j : Fin lanes, t.mem out j.val=value) := by
  obtain ⟨mid,first,supported,frame,observed⟩ := each 0 s positive ready
  let invariant (a : State Word) := axes a ∧ MatrixFrame out base a ∧ (∀ j : Fin lanes, a.mem out j.val=value)
  have reached : invariant mid :=
    ⟨supported,fun r i other => (frame r i (Or.inl other)).trans (init r i other),observed rfl init⟩
  have advance (g : Nat) (a : State Word) (active : g<limit) (state : invariant a) :
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ invariant t := by
    obtain ⟨t,run,next,kept,firstCell⟩ := each g a active state.1
    refine ⟨t,run,next,fun r i other => (kept r i (Or.inl other)).trans (state.2.1 r i other),?_⟩
    by_cases initial : g=0
    · exact firstCell initial state.2.1
    · intro j
      have below : width ≤ g*width := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right width (show 1 ≤ g by omega)
      have outside : j.val<g*width := j.isLt.trans_le (within.trans below)
      exact (kept out j.val (Or.inr (Or.inl outside))).trans (state.2.2 j)
  obtain ⟨t,tail,safe,done⟩ := verifyWritingLoop M b var limit body invariant advance 1 positive mid reached
  have ran : range M var 0 limit 1 body s = some t := by
    rw [range.eq_1]
    simp [positive,first.ran,tail]
  have safeAll : Safety.rangeSafe M b var 0 limit 1 body s := by
    rw [Safety.rangeSafe.eq_1]
    simp [positive,first.ran,first.safe,safe]
  exact ⟨t,Trace.rangeStmt ran safeAll,done.2⟩

#axiomsClean first_row_after_grouped
end
end VeriTile.Triton.FP.FA4MLA.Decode
