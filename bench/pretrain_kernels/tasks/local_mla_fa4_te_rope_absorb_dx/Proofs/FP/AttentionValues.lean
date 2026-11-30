import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateLogNormalizer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateJoinedOutputs
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AttentionValues
open local_mla_fa4_absorb_dx

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateProjections (keep)
open CandidateScoreSource (body slice limits)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 8400000

private abbrev backend := CandidateScores.backend
private abbrev machine (rest : Algebra Word) :=
  witnessRest (withKeyWidth (CandidateScores.argument rest))
private abbrev packedValues (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)

theorem first (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vmasked_fill_4" 131072 (fun i => fp (VeriTile.Triton.FP.NonAbsorbWideScore.newCausalWord i)))
    (values : packedValues s) :
    ∃ t, Trace (backend rest) limits (slice body 318 31) s t ∧
      MemoryAs t "candidate_vbmm_7" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vlogsumexp_2" 1024 lseCell := by
  obtain ⟨a, normalized, probability⟩ := CandidateNormalization.execute rest s .first logits
  obtain ⟨b, narrow, weights⟩ := CandidateValueCast.execute rest a .first probability
  obtain ⟨c, dotted, words⟩ := CandidateValueDot.First.execute rest b weights
    (keep (normalized.concat narrow) (by decide +kernel) values)
  obtain ⟨t, summed, sums⟩ := CandidateLogNormalizer.execute rest .first c
    (keep (normalized.concat (narrow.concat dotted)) (by decide +kernel) logits)
  exact ⟨t, pin (normalized.concat (narrow.concat (dotted.concat summed))) (by rfl),
    keep summed (by decide +kernel) words, sums⟩

theorem second (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vmasked_fill_5" 131072 (fun i => fp (VeriTile.Triton.FP.NonAbsorbWideScore.newCausalWord i)))
    (values : packedValues s) :
    ∃ t, Trace (backend rest) limits (slice body 385 31) s t ∧
      MemoryAs t "candidate_vbmm_9" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vlogsumexp_3" 1024 lseCell := by
  obtain ⟨a, normalized, probability⟩ := CandidateNormalization.execute rest s .second logits
  obtain ⟨b, narrow, weights⟩ := CandidateValueCast.execute rest a .second probability
  obtain ⟨c, dotted, words⟩ := CandidateValueDot.Second.execute rest b weights
    (keep (normalized.concat narrow) (by decide +kernel) values)
  obtain ⟨t, summed, sums⟩ := CandidateLogNormalizer.execute rest .second c
    (keep (normalized.concat (narrow.concat dotted)) (by decide +kernel) logits)
  exact ⟨t, pin (normalized.concat (narrow.concat (dotted.concat summed))) (by rfl),
    keep summed (by decide +kernel) words, sums⟩
private theorem join_layout :
    slice CandidateScoreSource.donor 446 5 ++ slice CandidateScoreSource.donor 451 5 =
      slice CandidateScoreSource.donor 446 10 := rfl

attribute [local irreducible] relabel in
theorem join (rest : Algebra Word) (s : State Word)
    (left : MemoryAs s "candidate_vbmm_7" 131072 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vbmm_9" 131072 (fun _ => bf plus16))
    (leftLse : MemoryAs s "candidate_vlogsumexp_2" 1024 lseCell)
    (rightLse : MemoryAs s "candidate_vlogsumexp_3" 1024 lseCell) :
    ∃ t, Trace (backend rest) limits (slice body 416 10) s t ∧
      MemoryAs t "candidate_vcat_5" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_6" 2048 (fun i => lseCell (i / 8)) := by
  let rename := CandidateScoreSource.Joined.names
  let seed := relabel rename.symm s
  obtain ⟨a, values, words⟩ := local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.values (machine rest) seed
    (source_memory (names := rename) (source := "candidate_vbmm_7") (target := "candidate_vbmm_7") (by decide +kernel) left)
    (source_memory (names := rename) (source := "candidate_vbmm_9") (target := "candidate_vbmm_9") (by decide +kernel) right)
  have leftAfter : MemoryAs a "candidate_vlogsumexp_2" 1024 lseCell := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) seed a values.ran).trans
      (source_memory (names := rename) (source := "candidate_vlogsumexp_2") (target := "candidate_vlogsumexp_2")
        (by decide +kernel) leftLse i live)
  have rightAfter : MemoryAs a "candidate_vlogsumexp_3" 1024 lseCell := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) seed a values.ran).trans
      (source_memory (names := rename) (source := "candidate_vlogsumexp_3") (target := "candidate_vlogsumexp_3")
        (by decide +kernel) rightLse i live)
  obtain ⟨t, normalized, normalizers⟩ := local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs.normalizers
    (machine rest) a leftAfter rightAfter
  have valuesAfter : MemoryAs t "candidate_vcat_9" 262144 (fun _ => bf plus16) := fun i live =>
    (preserved (backend rest) _ i _ (by decide +kernel) a t normalized.ran).trans (words i live)
  exact ⟨relabel rename t, CandidateScoreSource.Joined.transfer (backend rest) s t (pin (values.concat normalized) join_layout),
    target_memory (names := rename) (source := "candidate_vcat_9") (target := "candidate_vcat_5") (by decide +kernel) valuesAfter,
    target_memory (names := rename) (source := "candidate_vcat_10") (target := "candidate_vcat_6") (by decide +kernel) normalizers⟩

#axiomsClean first
#axiomsClean second
#axiomsClean join
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.AttentionValues
