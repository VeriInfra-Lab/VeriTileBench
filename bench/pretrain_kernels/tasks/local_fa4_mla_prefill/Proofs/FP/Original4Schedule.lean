import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalScores

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (verifyWritingLoop)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

def DotRow4 (s : State Word) : Prop :=
  ∀ col : Fin 128, s.mem "vbmm" col.val = bf16Cell (firstScores col)

def DotFrame4 (s t : State Word) : Prop :=
  ∀ (r : RegionName) i, r ≠ "vbmm" → t.mem r i=s.mem r i

structure OriginalMatmul4 (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word) : Prop where
  trace : Trace (model rest) b original4.surfaceBody s t
  observed : DotRow4 t
  frame : DotFrame4 s t

theorem original_dot_zero (rest : Algebra Word) (b : RegionName→Nat) (s t : State Word)
    (q : QueryConcat s) (k : KeyConcat s) (run : DotStep4 rest b 128 128 576 0 s t) :
    DotRow4 t := by
  intro col
  have value := run.output ((0 : Fin 128),col,PUnit.unit)
  simp only [dotAddress4,Fin.val_zero,Nat.zero_mul,Nat.zero_add] at value
  exact value.trans (first_original_dot_words rest s q k col)

attribute [local irreducible] prepareOriginal4 in
theorem execute_original_matmul4 (rest : Algebra Word) (b : RegionName→Nat) (s : State Word)
    (q : QueryConcat s) (k : KeyConcat s) (qBound : 1179648 ≤ b "vcat")
    (kBound : 147456 ≤ b "vcat_1") (out : 262144 ≤ b "vbmm") :
    ∃ t, OriginalMatmul4 rest b s t := by
  let a := prepareOriginal4 rest 128 128 576 s
  have init : Trace (model rest) b (startOriginal4 128 128 576) s a.val :=
    ⟨a.property,safePrepareOriginal4 rest 128 128 576 s b⟩
  have axes := preparedOriginal4 rest 128 128 576 s
  have inputMem : a.val.mem=s.mem := by
    unfold a prepareOriginal4
    rfl
  have q0 : QueryConcat a.val := by intro i; rw [inputMem]; exact q i
  have k0 : KeyConcat a.val := by intro j i; rw [inputMem]; exact k j i
  obtain ⟨first,group0⟩ := original_dot_step4 rest b 128 128 576 a.val 0 axes
    (by decide) (by decide) (by decide) qBound kBound out
  let invariant (t : State Word) :=
    AxesOriginal4 128 128 576 t ∧ DotFrame4 s t ∧ DotRow4 t
  have enter : invariant first := by
    refine ⟨group0.axes,?_,original_dot_zero rest b a.val first q0 k0 group0⟩
    intro r i other
    rw [group0.frame r i (Or.inl other),inputMem]
  have step (g : Nat) (t : State Word) (active : g<16) (ok : invariant t) :
      ∃ w, Trace (model rest) b (bodyOriginal4 128 128 576)
        (t.setReg "r4_group" .nat [] (fun _=>g)) w ∧ invariant w := by
    obtain ⟨w,ran⟩ := original_dot_step4 rest b 128 128 576 t g ok.1
      (by decide) (by decide) active qBound kBound out
    refine ⟨w,ran.trace,ran.axes,?_,?_⟩
    · intro r i other
      exact (ran.frame r i (Or.inl other)).trans (ok.2.1 r i other)
    · by_cases first : g=0
      · subst g
        have q' : QueryConcat t := by
          intro i
          rw [ok.2.1 "vcat" i.val (by decide)]
          exact q i
        have k' : KeyConcat t := by
          intro j i
          rw [ok.2.1 "vcat_1" (j.val*576+i.val) (by decide)]
          exact k j i
        exact original_dot_zero rest b t w q' k' ran
      · intro col
        have beforeGroup : col.val<g*16384 := by
          have := col.isLt
          omega
        rw [ran.frame "vbmm" col.val (Or.inr (Or.inl beforeGroup))]
        exact ok.2.2 col
  obtain ⟨last,ranTail,safeTail,done⟩ := verifyWritingLoop (model rest) b "r4_group" 16
    (bodyOriginal4 128 128 576) invariant step 1 (by decide) first enter
  have ran : range (model rest) "r4_group" 0 16 1 (bodyOriginal4 128 128 576) a.val = some last := by
    rw [range.eq_1]
    simp [group0.trace.ran,ranTail]
  have safe : Safety.rangeSafe (model rest) b "r4_group" 0 16 1 (bodyOriginal4 128 128 576) a.val := by
    rw [Safety.rangeSafe.eq_1]
    simp [group0.trace.ran,group0.trace.safe,safeTail]
  refine ⟨last,?_,done.2.2,done.2.1⟩
  rw [←widthOriginal4_exact,splitOriginal4]
  exact init.concat (Trace.rangeStmt ran safe)

#axiomsClean original_dot_zero
#axiomsClean execute_original_matmul4
end
end VeriTile.Triton.FP.FA4MLA.Prefill
