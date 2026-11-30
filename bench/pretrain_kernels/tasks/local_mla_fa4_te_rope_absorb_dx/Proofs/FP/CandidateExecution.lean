import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.InputGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.GradientRotation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateExecution
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_te_rope_nonabsorb_dx.CandidateRotationRun (keep_coefficients)
open NumericalModel (model rotaryOperand)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
private abbrev body := Kernels.candidate.surfaceBody
private abbrev caps := WitnessInput.bounds
private abbrev part (i n : Nat) := (body.drop i).take n

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) caps body (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf plus16 := by
  let s := job.initial WitnessInput.sample
  have inputs : Inputs s := by constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have upstream : ProjectionOperands.InputGradient s := by
    intro i hi
    rw [Invocation.initial_mem]
    exact WitnessInput.gradient i hi
  let cfg := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.candidateSeed (rotaryOperand rest)
  obtain ⟨a, packing, packed⟩ := CandidatePacked.execute cfg s inputs upstream
  obtain ⟨b, attention, ready⟩ := CandidateForward.execute rest a packed
  have front : Trace (model rest) caps (body.take 471) s b := pin (packing.concat attention) (by rfl)
  have saved := SavedInputWords.afterForward rest s b inputs front
  have cut : body.take 301 ++ part 301 170 = body.take 471 := rfl
  obtain ⟨a301, angles, later⟩ := split (pin front cut.symm)
  have table := AngleEvidence.read (rotaryOperand rest) s a301 angles
  obtain ⟨c, reverse, heads⟩ := BackwardHeads.execute rest b ready
  have tableC := keep_coefficients (later.concat reverse) table
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, rotation, key, query⟩ := GradientRotation.execute rest c heads tableC
  have prep := reverse.concat rotation
  have savedD : SavedInputWords.Saved d :=
    ⟨keep prep (by decide +kernel) saved.queryInput,
      keep prep (by decide +kernel) saved.queryNorm,
      keep prep (by decide +kernel) saved.keyInput,
      keep prep (by decide +kernel) saved.keyNorm,
      keep prep (by decide +kernel) saved.queryGain,
      keep prep (by decide +kernel) saved.keyGain,
      keep prep (by decide +kernel) saved.queryWeight,
      keep prep (by decide +kernel) saved.queryHeads,
      keep prep (by decide +kernel) saved.keyWeight⟩
  obtain ⟨t, output, value⟩ := InputGradient.execute rest d savedD
    (keep rotation (by decide +kernel) heads.latent) key query
  exact ⟨t, pin (front.concat (prep.concat output)) (by rfl), value⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateExecution
