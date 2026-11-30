import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_wgrad.Proofs.FP.WritingLoop
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.WordModel

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (verifyWritingLoop verifiedWritingLoop)
noncomputable section

def MatrixFrame (output : RegionName) (s t : State Word) : Prop :=
  ∀ r i, r ≠ output → t.mem r i=s.mem r i

def GroupFrame (output : RegionName) (width g : Nat) (s t : State Word) : Prop :=
  ∀ r i, r ≠ output ∨ i < g*width ∨ (g+1)*width ≤ i → t.mem r i=s.mem r i

theorem first_cell_after_grouped (M : Algebra Word) (b : RegionName→Nat)
    (var : RegName) (limit width : Nat) (positive : 0 < limit) (wpos : 0 < width)
    (body : List ComputeStmt) (out : RegionName) (value : Cell Word)
    (axes : State Word → Prop) (base s : State Word) (ready : axes s) (init : MatrixFrame out base s)
    (each : ∀ g a, g < limit → axes a →
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ axes t ∧ GroupFrame out width g a t ∧
        (g=0 → MatrixFrame out base a → t.mem out 0=value)) :
    ∃ t, Trace M b [.forRangeDyn var (.constNat 0) (.constNat limit) (.constNat 1) body] s t ∧
      MatrixFrame out base t ∧ t.mem out 0=value := by
  obtain ⟨mid,first,supported,frame,observed⟩ := each 0 s positive ready
  let invariant (a : State Word) := axes a ∧ MatrixFrame out base a ∧ a.mem out 0=value
  have reached : invariant mid :=
    ⟨supported,fun r i other => (frame r i (Or.inl other)).trans (init r i other),observed rfl init⟩
  have advance (g : Nat) (a : State Word) (active : g<limit) (state : invariant a) :
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ invariant t := by
    obtain ⟨t,run,next,kept,firstCell⟩ := each g a active state.1
    refine ⟨t,run,next,fun r i other => (kept r i (Or.inl other)).trans (state.2.1 r i other),?_⟩
    by_cases initial : g=0
    · exact firstCell initial state.2.1
    · have outside : 0<g*width := Nat.mul_pos (Nat.pos_of_ne_zero initial) wpos
      exact (kept out 0 (Or.inr (Or.inl outside))).trans state.2.2
  obtain ⟨t,tail,safe,done⟩ := verifyWritingLoop M b var limit body invariant advance 1 positive mid reached
  have ran : range M var 0 limit 1 body s = some t := by
    rw [range.eq_1]
    simp [positive,first.ran,tail]
  have safeAll : Safety.rangeSafe M b var 0 limit 1 body s := by
    rw [Safety.rangeSafe.eq_1]
    simp [positive,first.ran,first.safe,safe]
  exact ⟨t,Trace.rangeStmt ran safeAll,done.2⟩

theorem frame_after_grouped (M : Algebra Word) (b : RegionName→Nat)
    (var : RegName) (limit : Nat) (body : List ComputeStmt) (out : RegionName)
    (axes : State Word → Prop) (base s : State Word) (ready : axes s) (init : MatrixFrame out base s)
    (each : ∀ g a, g < limit → axes a →
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ axes t ∧ MatrixFrame out a t) :
    ∃ t, Trace M b [.forRangeDyn var (.constNat 0) (.constNat limit) (.constNat 1) body] s t ∧
      MatrixFrame out base t := by
  let invariant (a : State Word) := axes a ∧ MatrixFrame out base a
  have advance (g : Nat) (a : State Word) (active : g<limit) (atA : invariant a) :
      ∃ t, Trace M b body (a.setReg var .nat [] (fun _=>g)) t ∧ invariant t := by
    obtain ⟨t,run,ok,kept⟩ := each g a active atA.1
    exact ⟨t,run,ok,fun r i other => (kept r i other).trans (atA.2 r i other)⟩
  obtain ⟨t,trace,valid⟩ := verifiedWritingLoop M b var limit body invariant advance s ⟨ready,init⟩
  exact ⟨t,trace,valid.2⟩

#axiomsClean first_cell_after_grouped
#axiomsClean frame_after_grouped
end
end VeriTile.Triton.FP.FA4MLA.Prefill
