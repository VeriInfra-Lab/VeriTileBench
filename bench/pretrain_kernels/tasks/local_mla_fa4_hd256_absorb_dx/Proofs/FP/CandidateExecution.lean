import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateGradientPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open CandidateRotaryGradient (stitch keep)
open CandidateFrontSource (targetBody limits slice)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open Arithmetic (withBf16Add withBf16Negate)
open GradientModel (withLiterals)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 10500000

abbrev backend := BackendAgreement.candidate

private theorem write_layout :
    (targetBody.drop 982).take 9 = targetBody.drop 982 := rfl

private theorem tail_layout :
    slice targetBody 426 565 = targetBody.drop 426 := rfl

attribute [local irreducible] Kernels.candidate in
theorem execute_prepared (rest : Algebra Word) (a : State Word)
    (saved : CandidateSaved.Saved a) (input : CandidateForward.Ready a)
    (heads : CandidateHeadGradientWords.Coefficients a) :
    ∃ t, Trace (backend rest) limits (targetBody.drop 426) a t ∧ t.mem "out" 0 = bf plus16 := by
  let literals := withLiterals rest
  let configured := withBf16Add (withBf16Negate literals)
  obtain ⟨b, attention, joined, coefficients⟩ := CandidateGradientPrefix.execute_backward configured a input heads
  obtain ⟨c, rotary, ready⟩ := CandidateRotaryGradient.execute literals b joined coefficients
  have rotaryAligned : Trace (backend rest) limits (slice targetBody 687 124) b c :=
    Eq.mp (congrArg (fun m => Trace m limits (slice targetBody 687 124) b c)
      (BackendAgreement.gradient_model rest)) rotary
  have backward := stitch 426 261 124 attention rotaryAligned
  have beforeNorm : CandidateSaved.Saved c :=
    ⟨keep backward (by decide +kernel) saved.queryInput, keep backward (by decide +kernel) saved.queryNorm,
      keep backward (by decide +kernel) saved.keyInput, keep backward (by decide +kernel) saved.keyNorm,
      keep backward (by decide +kernel) saved.queryGain, keep backward (by decide +kernel) saved.keyGain,
      keep backward (by decide +kernel) saved.queryWeight, keep backward (by decide +kernel) saved.queryHeads,
      keep backward (by decide +kernel) saved.keyWeight⟩
  obtain ⟨d, rms, keyWord, queryWord⟩ := CandidateGradientTail.execute rest c beforeNorm ready
  obtain ⟨t, out, observed⟩ := OutputStore.candidate (withBf16Negate literals) d keyWord queryWord
  have rmsAligned : Trace (backend rest) limits (slice targetBody 811 171) c d :=
    Eq.mp (congrArg (fun m => Trace m limits (slice targetBody 811 171) c d)
      (BackendAgreement.gradient_model rest)) rms
  have write : Trace (backend rest) limits (slice targetBody 982 9) d t := pin out write_layout.symm
  exact ⟨t, pin (stitch 426 556 9 (stitch 426 385 171 backward rmsAligned) write) tail_layout, observed⟩

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf plus16 := by
  let configured := withBf16Add (withBf16Negate (withLiterals rest))
  obtain ⟨a, setup, rotated, saved⟩ := CandidateSaved.execute (withLog configured) s input gradient
  obtain ⟨b, attention, forward⟩ := CandidateForward.execute configured a rotated
  have beforeGradient : CandidateSaved.Saved b :=
    ⟨keep attention (by decide +kernel) saved.queryInput, keep attention (by decide +kernel) saved.queryNorm,
      keep attention (by decide +kernel) saved.keyInput, keep attention (by decide +kernel) saved.keyNorm,
      keep attention (by decide +kernel) saved.queryGain, keep attention (by decide +kernel) saved.keyGain,
      keep attention (by decide +kernel) saved.queryWeight, keep attention (by decide +kernel) saved.queryHeads,
      keep attention (by decide +kernel) saved.keyWeight⟩
  obtain ⟨t, tail, observed⟩ := execute_prepared rest b beforeGradient forward
    (keep attention (by decide +kernel) rotated.keyHeads)
  have prepared : Trace (backend rest) limits (targetBody.take 256) s a := setup
  have start := concatenate_prefix (body := targetBody) (offset := 256) (count := 170) prepared attention
  exact ⟨t, concatenate_tail (body := targetBody) (offset := 426) start tail, observed⟩

#axiomsClean execute_prepared
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateExecution
