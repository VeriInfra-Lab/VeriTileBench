import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.LatentProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardFirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardSecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardMaskSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardProbabilitySource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardProbabilitySource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.AttentionWords

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp scoreWord newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_dx.CandidateScores (argument backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_lseonly_dx
open ForwardProbabilitySource (targetBody limits slice)
open ForwardProbabilities (Weights maskedRegion port Logits)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

private def scoreOffset : Sequence → Nat
  | .first => 319
  | .second => 402

attribute [local irreducible] relabel in
private theorem second_mask (rest : Algebra Word) (s : State Word)
    (rotary : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp zero32))
    (content : MemoryAs s "candidate_vmm_5" 131072 (fun _ => fp scoreWord)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 375 27) s t ∧
      MemoryAs t (maskedRegion .second) 131072 (fun i => fp (newCausalWord i)) := by
  let rename := ForwardMaskSource.names
  obtain ⟨t, ran, logits⟩ := ForwardFirstScores.mask (argument rest) (relabel rename.symm s)
    (source_memory (names := rename) (by decide +kernel) rotary)
    (source_memory (names := rename) (by decide +kernel) content)
  exact ⟨relabel rename t, ForwardMaskSource.Second.transport (backend rest) s t ran,
    target_memory (names := rename) (by decide +kernel) logits⟩

private theorem cast_layout (seq : Sequence) :
    slice ForwardProbabilitySource.donorBody (CandidateNormalization.offset seq) 11 ++
      slice ForwardProbabilitySource.donorBody (CandidateValueCast.offset seq) 5 =
      slice ForwardProbabilitySource.donorBody (CandidateNormalization.offset seq) 16 := by
  cases seq <;> rfl

attribute [local irreducible] relabel in
private theorem narrow (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (logits : MemoryAs s (maskedRegion seq) 131072 (fun i => fp (newCausalWord i))) :
    ∃ t, Trace (backend rest) limits (slice targetBody (scoreOffset seq) 16) s t ∧ Weights seq t := by
  let rename := ForwardProbabilitySource.names
  obtain ⟨a, normalized, prob⟩ := CandidateNormalization.execute rest (relabel rename.symm s) seq
    (source_memory (names := rename) (by cases seq <;> decide +kernel) logits)
  obtain ⟨t, narrowed, words⟩ := CandidateValueCast.execute rest a seq prob
  have ran := pin (normalized.concat narrowed) (cast_layout seq)
  have finished : Trace (backend rest) limits (slice targetBody (scoreOffset seq) 16) s (relabel rename t) := by
    cases seq
    · exact ForwardProbabilitySource.First.transport (backend rest) s t ran
    · exact ForwardProbabilitySource.Second.transport (backend rest) s t ran
  exact ⟨relabel rename t, finished,
    target_memory (names := rename) (source := CandidateValueCast.output seq) (target := port seq)
      (by cases seq <;> decide +kernel) words⟩


theorem first (rest : Algebra Word) (s : State Word)
    (rotary : MemoryAs s "candidate_vbmm_1" 131072 (fun _ => fp zero32))
    (query : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (key : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 274 69) s t ∧
      ForwardValueDots.Result t .first ∧ Logits .first t := by
  obtain ⟨a, product, payload⟩ := LatentProducts.first rest s query key
  obtain ⟨b, mask, scores⟩ := ForwardFirstScores.mask (argument rest) a
    (keep product (by decide +kernel) rotary) payload
  obtain ⟨c, cast, probability⟩ := narrow rest .first b scores
  obtain ⟨t, values, heads⟩ := ForwardValueDots.first rest c probability
    (keep (product.concat (mask.concat cast)) (by decide +kernel) key)
  exact ⟨t, pin (product.concat (mask.concat (cast.concat values))) (by rfl), heads,
    keep (cast.concat values) (by decide +kernel) scores⟩
#axiomsClean first

theorem second (rest : Algebra Word) (s : State Word)
    (rotary : MemoryAs s "candidate_vbmm_2" 131072 (fun _ => fp zero32))
    (query : MemoryAs s "candidate_vbmm" 1048576 AbsorbedQuery.outputWord)
    (key : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) limits (slice targetBody 357 69) s t ∧
      ForwardValueDots.Result t .second ∧ Logits .second t := by
  obtain ⟨a, product, payload⟩ := LatentProducts.second rest s query key
  obtain ⟨b, mask, scores⟩ := second_mask rest a
    (keep product (by decide +kernel) rotary) payload
  obtain ⟨c, cast, probability⟩ := narrow rest .second b scores
  obtain ⟨t, values, heads⟩ := ForwardValueDots.second rest c probability
    (keep (product.concat (mask.concat cast)) (by decide +kernel) key)
  exact ⟨t, pin (product.concat (mask.concat (cast.concat values))) (by rfl), heads,
    keep (cast.concat values) (by decide +kernel) scores⟩
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.AttentionWords
