import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardHeadValues
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardOutputs

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14500000

private abbrev surface := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev bounds := local_mla_fa4_absorb_fwd.WitnessInput.bounds

private theorem join_value (p : List ComputeStmt) (offset : Nat) :
    (p.drop offset).take 75 ++ (p.drop (offset+75)).take 8 =
      (p.drop offset).take 83 := by
  rw [← List.drop_drop (i := 75) (j := offset), ← List.take_add]

attribute [local irreducible] local_mla_fa4_absorb_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s) :
    ∃ t, Trace (backend rest) bounds (surface.take 435) s t ∧ ForwardHeadValues.Output t := by
  obtain ⟨a, projected, ready⟩ := CandidateRotaryAndAbsorption.execute (argument rest) s inputs
  obtain ⟨b, firstProb, firstWords⟩ := ForwardProbabilities.execute rest .first a ready
  obtain ⟨c, firstDot, firstValue⟩ := ForwardValueDots.first rest b firstWords
    (keep firstProb (by decide +kernel) ready.keyLatent)
  have first := pin (firstProb.concat firstDot) (join_value surface 260)
  have secondInput : CandidateRotaryAndAbsorption.Prepared c :=
    ⟨keep first (by decide +kernel) ready.queryRotation, keep first (by decide +kernel) ready.keyRotation,
      keep first (by decide +kernel) ready.absorbedQuery, keep first (by decide +kernel) ready.keyLatent,
      keep first (by decide +kernel) ready.keyHeads, keep first (by decide +kernel) ready.outputWeight⟩
  obtain ⟨d, secondProb, secondWords⟩ := ForwardProbabilities.execute rest .second c secondInput
  obtain ⟨e, secondDot, secondValue⟩ := ForwardValueDots.second rest d secondWords
    (keep secondProb (by decide +kernel) secondInput.keyLatent)
  have second := pin (secondProb.concat secondDot) (join_value surface 343)
  obtain ⟨t, joined, heads⟩ := ForwardHeadValues.execute rest e
    (keep second (by decide +kernel) firstValue) secondValue
    (keep second (by decide +kernel) secondInput.keyHeads)
  have afterFirst := concatenate_prefix (body := surface) (offset := 260) (count := 83) projected first
  have afterSecond := concatenate_prefix (body := surface) (offset := 343) (count := 83) afterFirst second
  exact ⟨t, concatenate_prefix (body := surface) (offset := 426) (count := 9) afterSecond joined, heads⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardOutputs
