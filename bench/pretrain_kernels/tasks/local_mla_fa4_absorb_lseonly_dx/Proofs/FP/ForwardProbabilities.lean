import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardFirstScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardSecondScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardMaskSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardProbabilitySource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardProbabilitySource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardProbabilities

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
open ForwardProbabilitySource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

def start : Sequence → Nat
  | .first => 260
  | .second => 343

def port : Sequence → RegionName
  | .first => "candidate_vto_copy_24"
  | .second => "candidate_vto_copy_29"

def maskedRegion : Sequence → RegionName
  | .first => "candidate_vmasked_fill_2"
  | .second => "candidate_vmasked_fill_3"

private def scoreOffset : Sequence → Nat
  | .first => 319
  | .second => 402

abbrev Weights (seq : Sequence) (s : State Word) :=
  MemoryAs s (port seq) 131072 (fun i => bf (local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.word i))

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

private theorem score_layout (seq : Sequence) :
    slice targetBody (start seq) 32 ++ slice targetBody (start seq + 32) 27 =
      slice targetBody (start seq) 59 := by cases seq <;> rfl

private theorem masked (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (inputs : CandidateRotaryAndAbsorption.Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (start seq) 59) s t ∧
      MemoryAs t (maskedRegion seq) 131072 (fun i => fp (newCausalWord i)) := by
  cases seq
  · obtain ⟨a, stem, rotary, content⟩ := ForwardFirstScores.stem (argument rest) s inputs
    obtain ⟨t, mask, logits⟩ := ForwardFirstScores.mask (argument rest) a rotary content
    exact ⟨t, pin (stem.concat mask) (score_layout .first), logits⟩
  · obtain ⟨a, stem, rotary, content⟩ := ForwardSecondScores.stem (argument rest) s inputs
    obtain ⟨t, mask, logits⟩ := second_mask rest a rotary content
    exact ⟨t, pin (stem.concat mask) (score_layout .second), logits⟩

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

private theorem layout (seq : Sequence) :
    slice targetBody (start seq) 59 ++ slice targetBody (scoreOffset seq) 16 =
      slice targetBody (start seq) 75 := by cases seq <;> rfl

abbrev Logits (seq : Sequence) (s : State Word) :=
  MemoryAs s (maskedRegion seq) 131072 (fun i => fp (newCausalWord i))

theorem execute_with_logits (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (inputs : CandidateRotaryAndAbsorption.Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (start seq) 75) s t ∧
      Weights seq t ∧ Logits seq t := by
  obtain ⟨a, score, logits⟩ := masked rest seq s inputs
  obtain ⟨t, cast, weights⟩ := narrow rest seq a logits
  exact ⟨t, pin (score.concat cast) (layout seq), weights,
    keep cast (by cases seq <;> decide +kernel) logits⟩

theorem execute (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (inputs : CandidateRotaryAndAbsorption.Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (start seq) 75) s t ∧ Weights seq t := by
  obtain ⟨t, trace, weights, _⟩ := execute_with_logits rest seq s inputs
  exact ⟨t, trace, weights⟩

#axiomsClean execute_with_logits
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_lseonly_dx.ForwardProbabilities
