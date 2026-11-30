import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateGradientNormalize
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateLogNormalizerWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNormalizeWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.HD256NonAbsorbScore (scaledHDScore newCausalHDWord projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp causalOff exact_exps)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateGradientNormalize

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

abbrev LogNormalizers (s : State Word) :=
  MemoryAs s "candidate_vcat_10" 2048 (fun _ => fp scaledHDScore)

abbrev MaskedScores (s : State Word) (seq : Sequence) :=
  MemoryAs s (input seq .subtract) 131072 (fun i => fp (newCausalHDWord i))

def shifted (i : Nat) : FP.Value .fp32 := if causalOff i then negativeInfinity else zero32
def probability (i : Nat) : FP.Value .fp32 := if causalOff i then zero32 else one32

theorem normalizers (s : State Word)
    (saved : MemoryAs s "candidate_vcat_10" 2048
      (fun i => local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs.lseCell (i / 8))) :
    LogNormalizers s := by
  intro i fit
  simpa only [local_mla_fa4_hd256_absorb_sink_dsink.CandidateJoinedOutputs.lseCell,
    CandidateLogNormalizerWords.normalizer] using saved i fit

private theorem subtract_cell (s : State Word) (seq : Sequence) (i : Nat) (fit : i < 131072)
    (scores : MaskedScores s seq) (saved : LogNormalizers s) :
    FP.sub .ieeeValue ((s.mem (input seq .subtract) (scoreAddress i)).read .real).f32
      ((s.mem "candidate_vcat_10" (normalizerAddress seq i)).read .real).f32 = shifted i := by
  rw [score_address i fit, scores i fit, saved _ (normalizer_fit seq i)]
  simp only [read_fp, newCausalHDWord, shifted]
  split <;> decide +kernel

private theorem subtract_word (rest : Algebra Word) (s : State Word) (seq : Sequence) (rows : Nat)
    (fits : rows ≤ 131072) (scores : MaskedScores s seq) (saved : LogNormalizers s) :
    MemoryAs (evaluate rest rows seq .subtract s).val (output seq .subtract) rows (fun i => fp (shifted i)) := by
  intro i live
  have word := congrArg fp (subtract_cell s seq i (live.trans_le fits) scores saved)
  cases seq
  · simp only [evaluate, output]
    rw [dense_at rows "candidate_vsub_7" _ _ i live]
    exact word
  · simp only [evaluate, output]
    rw [dense_at rows "candidate_vsub_11" _ _ i live]
    exact word

private theorem exp_word (rest : Algebra Word) (s : State Word) (seq : Sequence) (rows : Nat)
    (fits : rows ≤ 131072)
    (delta : MemoryAs s (input seq .exp) 131072 (fun i => fp (shifted i))) :
    MemoryAs (evaluate rest rows seq .exp s).val (output seq .exp) rows (fun i => fp (probability i)) := by
  let numerical := projectionRest (literalRest (withBf16Sums (withKeyWidth (withLog rest))))
  intro i live
  have bin := exact_exps numerical (some ComputeDType.fp32)
  have expShift :
      (backend rest).unary (some .fp32) .exp (store32 (shifted i)) = store32 (probability i) := by
    unfold shifted probability
    split
    · exact bin.2.1
    · exact bin.1
  cases seq <;> simp only [evaluate, output, input] at delta ⊢
  all_goals
    rw [dense_at rows _ _ _ i live]
    have address := score_address i (live.trans_le fits)
    simp only [scoreAddress] at address
    simp only [Fin.val_mk, address]
    rw [delta i (live.trans_le fits)]
    simp only [read_fp, expShift]
    rfl

private abbrev body := Kernels.candidate.surfaceBody

private theorem layout (seq : Sequence) :
    (body.drop (offset seq .subtract)).take 5 ++ (body.drop (offset seq .exp)).take 5 =
      (body.drop (offset seq .subtract)).take 10 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate evaluate in
theorem execute (rest : Algebra Word) (s : State Word) (seq : Sequence)
    (scores : MaskedScores s seq) (saved : LogNormalizers s) :
    ∃ t, Trace (backend rest) WitnessInput.bounds ((body.drop (offset seq .subtract)).take 10) s t ∧
      MemoryAs t (output seq .exp) 131072 (fun i => fp (probability i)) := by
  let a := (evaluate rest 131072 seq .subtract s).val
  let t := (evaluate rest 131072 seq .exp a).val
  have shiftedWords : MemoryAs a (input seq .exp) 131072 (fun i => fp (shifted i)) := by
    have h := subtract_word rest s seq 131072 (Nat.le_refl _) scores saved
    cases seq <;> exact h
  have first := CandidateGradientNormalize.execute rest seq .subtract s
  have last := CandidateGradientNormalize.execute rest seq .exp a
  exact ⟨t, pin (first.concat last) (layout seq), exp_word rest a seq 131072 (Nat.le_refl _) shiftedWords⟩

#axiomsClean normalizers
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientNormalizeWords
