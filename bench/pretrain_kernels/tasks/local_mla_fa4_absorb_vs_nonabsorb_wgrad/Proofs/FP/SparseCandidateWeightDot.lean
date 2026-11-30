import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateWeightCell

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf indexed_loop witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_wgrad.CandidateWeightTile
open SparseCandidateJoinPlan (joinedWord)

noncomputable section
set_option maxRecDepth 22500
set_option maxHeartbeats 3300000
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

open SparseCandidateWeightCell (Gradient Coefficients Result at_cell)

private abbrev limits := BufferBounds.bounds

private theorem actualSource (part : Portion) :
    (code (rowCount part) 512 part).surfaceBody =
      (Kernels.candidate.surfaceBody.drop (offset part)).take 4 := by
  cases part <;> rfl

private def Progress (part : Portion) (g : Nat) (s : State Word) : Prop :=
  if g = 0 then Axes (rowCount part) 512 part s ∧ Gradient s part ∧ Coefficients s else Result s part

attribute [local irreducible] prepare group_run Kernels.candidate in
theorem execute (rest : Algebra Word) (part : Portion) (s : State Word)
    (left : Gradient s part) (right : Coefficients s) :
    ∃ t, Trace (backend rest) limits ((Kernels.candidate.surfaceBody.drop (offset part)).take 4) s t ∧
      Result t part := by
  let rows := rowCount part
  let a := prepare rest rows 512 part s
  have trace : Trace (backend rest) limits (axesCode rows 512 part) s a.val :=
    ⟨a.property, prepare_safe rest rows 512 part s limits⟩
  have mem : a.val.mem = s.mem := by
    unfold a rows prepare
    cases part <;> rfl
  have start : Progress part 0 a.val := by
    simp only [Progress]
    exact ⟨axes_ready rest rows 512 part s, fun i live => (congrFun (congrFun mem _) i).trans (left i live),
      fun i live => (congrFun (congrFun mem _) i).trans (right i live)⟩
  have advance (g : Nat) (p : State Word) (live : g < 1) (before : Progress part g p) :
      ∃ t, Trace (backend rest) limits (groupCode rows 512 part)
        (p.setReg (groupName part) .nat [] (fun _ => g)) t ∧ Progress part (g + 1) t := by
    have gZero : g = 0 := by omega
    subst g
    simp only [Progress] at before
    obtain ⟨axes, lhs, rhs⟩ := before
    let t := group_run rest rows 512 part p 0 axes
    have ran : Trace (backend rest) limits (groupCode rows 512 part)
        (p.setReg (groupName part) .nat [] (fun _ => 0)) t.val :=
      ⟨t.property, group_safe rest rows 512 part p 0 axes limits (Nat.le_refl _) (Nat.le_refl _) rfl
        (by cases part <;> decide +kernel) (by decide +kernel) (by cases part <;> decide +kernel)⟩
    exact ⟨t.val, ran, at_cell rest part p axes lhs rhs⟩
  obtain ⟨t, tail, result⟩ := indexed_loop (backend rest) limits (groupName part) 1 (groupCode rows 512 part)
    (Progress part) a.val start advance
  have combined : Trace (backend rest) limits (code rows 512 part).surfaceBody s t := by
    rw [partition]
    exact trace.concat tail
  exact ⟨t, pin combined (actualSource part), result⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateWeightDot
