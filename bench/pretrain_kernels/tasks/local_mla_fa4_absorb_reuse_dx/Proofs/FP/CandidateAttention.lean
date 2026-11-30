import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_lseonly_dx.Proofs.FP.ForwardHeadValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateLogNormalizer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.FirstWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.SecondWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.FirstValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.SecondValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.JoinValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateForwardSource.Heads
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateNormalizerSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateNormalizerSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_dx.Proofs.FP.CandidateLogJoinSource.Concatenate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs model fp witnessRest newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_absorb_dx
open local_mla_fa4_absorb_lseonly_dx
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (normalizers lseCell)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateForwardSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

abbrev Prepared := CandidateRotaryAndAbsorption.Prepared
abbrev LogSumExp (s : State Word) :=
  MemoryAs s "candidate_vcat_3" 2048 (fun i => lseCell (i / 8))

private abbrev forward := CandidateForwardSource.names

private theorem project_input {s : State Word} (data : Prepared s) :
    Prepared (relabel forward.symm s) :=
  ⟨source_memory (names := forward) (by decide +kernel) data.queryRotation,
    source_memory (names := forward) (by decide +kernel) data.keyRotation,
    source_memory (names := forward) (by decide +kernel) data.absorbedQuery,
    source_memory (names := forward) (by decide +kernel) data.keyLatent,
    source_memory (names := forward) (by decide +kernel) data.keyHeads,
    source_memory (names := forward) (by decide +kernel) data.outputWeight⟩

private def offset : Sequence → Nat
  | .first => 260
  | .second => 354

private def logPort : Sequence → RegionName
  | .first => "candidate_vlogsumexp"
  | .second => "candidate_vlogsumexp_1"

private theorem retain {M : Algebra Word} {code : List ComputeStmt} {a b : State Word}
    (ran : Trace M limits code a b) (data : Prepared a)
    (frames : code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat") = Bool.true ∧
      code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vcat_1") = Bool.true ∧
      code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vbmm") = Bool.true ∧
      code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_19") = Bool.true ∧
      code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_5") = Bool.true ∧
      code.all (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.avoids "candidate_vto_copy_6") = Bool.true) :
    Prepared b := by
  obtain ⟨q, k, absorbed, latent, heads, output⟩ := frames
  exact ⟨keep ran q data.queryRotation, keep ran k data.keyRotation,
    keep ran absorbed data.absorbedQuery, keep ran latent data.keyLatent,
    keep ran heads data.keyHeads, keep ran output data.outputWeight⟩

attribute [local irreducible] relabel in
private theorem probabilities (rest : Algebra Word) (seq : Sequence) (s : State Word) (data : Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 75) s t ∧
      ForwardProbabilities.Weights seq t ∧ ForwardProbabilities.Logits seq t := by
  obtain ⟨t, ran, weights, logits⟩ := ForwardProbabilities.execute_with_logits rest seq
    (relabel forward.symm s) (project_input data)
  have source : Trace (backend rest) limits (slice targetBody (offset seq) 75) s (relabel forward t) := by
    cases seq
    · exact CandidateForwardSource.FirstWeights.transport (backend rest) s t ran
    · exact CandidateForwardSource.SecondWeights.transport (backend rest) s t ran
  exact ⟨relabel forward t, source,
    target_memory (names := forward) (by cases seq <;> decide +kernel) weights,
    target_memory (names := forward) (by cases seq <;> decide +kernel) logits⟩

attribute [local irreducible] relabel in
private theorem values (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (weights : ForwardProbabilities.Weights seq s)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ =>
      VeriTile.Triton.FP.NonAbsorbWideScore.bf ScoreWitness.keyLatent)) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 75) 8) s t ∧
      ForwardValueDots.Result t seq := by
  let seed := relabel forward.symm s
  have coeff := source_memory (names := forward) (source := "candidate_vto_copy_19")
    (target := "candidate_vto_copy_19") (by decide +kernel) latent
  cases seq
  · obtain ⟨t, ran, result⟩ := ForwardValueDots.first rest seed
      (source_memory (names := forward) (by decide +kernel) weights) coeff
    exact ⟨relabel forward t, CandidateForwardSource.FirstValues.transport (backend rest) s t ran,
      target_memory (names := forward) (by decide +kernel) result⟩
  · obtain ⟨t, ran, result⟩ := ForwardValueDots.second rest seed
      (source_memory (names := forward) (by decide +kernel) weights) coeff
    exact ⟨relabel forward t, CandidateForwardSource.SecondValues.transport (backend rest) s t ran,
      target_memory (names := forward) (by decide +kernel) result⟩

attribute [local irreducible] relabel in
private theorem logarithm (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (scores : ForwardProbabilities.Logits seq s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq + 83) 11) s t ∧
      MemoryAs t (logPort seq) 1024 lseCell := by
  let rename := CandidateNormalizerSource.names
  obtain ⟨t, ran, logarithms⟩ := CandidateLogNormalizer.execute rest seq (relabel rename.symm s)
    (source_memory (names := rename) (by cases seq <;> decide +kernel) scores)
  have bound : Trace (backend rest) limits (slice targetBody (offset seq + 83) 11) s (relabel rename t) := by
    cases seq
    · exact CandidateNormalizerSource.First.transport (backend rest) s t ran
    · exact CandidateNormalizerSource.Second.transport (backend rest) s t ran
  exact ⟨relabel rename t, bound, target_memory (names := rename) (by cases seq <;> decide +kernel) logarithms⟩

private theorem phase_layout (seq : Sequence) :
    slice targetBody (offset seq) 75 ++
      (slice targetBody (offset seq+75) 8 ++ slice targetBody (offset seq+83) 11) =
        slice targetBody (offset seq) 94 := by cases seq <;> rfl

attribute [local irreducible] Kernels.candidate in
private theorem phase (rest : Algebra Word) (seq : Sequence) (s : State Word) (data : Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody (offset seq) 94) s t ∧
      ForwardValueDots.Result t seq ∧ MemoryAs t (logPort seq) 1024 lseCell := by
  obtain ⟨a, counted, weights, scores⟩ := probabilities rest seq s data
  obtain ⟨b, dotted, readback⟩ := values rest seq a weights
    (keep counted (by cases seq <;> decide +kernel) data.keyLatent)
  obtain ⟨t, logged, logs⟩ := logarithm rest seq b (keep dotted (by cases seq <;> decide +kernel) scores)
  exact ⟨t, pin (counted.concat (dotted.concat logged)) (phase_layout seq),
    keep logged (by cases seq <;> decide +kernel) readback, logs⟩

attribute [local irreducible] relabel in
private theorem join (rest : Algebra Word) (s : State Word)
    (first : MemoryAs s (logPort .first) 1024 lseCell)
    (second : MemoryAs s (logPort .second) 1024 lseCell) :
    ∃ t, Trace (backend rest) limits (slice targetBody 453 5) s t ∧ LogSumExp t := by
  let rename := CandidateLogJoinSource.names
  obtain ⟨t, ran, lse⟩ := normalizers (witnessRest (withKeyWidth (argument rest)))
    (relabel rename.symm s) (source_memory (names := rename) (by decide +kernel) first)
    (source_memory (names := rename) (by decide +kernel) second)
  exact ⟨relabel rename t, CandidateLogJoinSource.Concatenate.transport (backend rest) s t ran,
    target_memory (names := rename) (by decide +kernel) lse⟩

private theorem layout :
    slice targetBody 260 94 ++ (slice targetBody 354 94 ++ (slice targetBody 448 5 ++
      (slice targetBody 453 5 ++ slice targetBody 458 4))) = slice targetBody 260 202 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (prepared : Prepared s) :
    ∃ t, Trace (backend rest) limits (slice targetBody 260 202) s t ∧
      ForwardHeadValues.Output t ∧ LogSumExp t := by
  let M := backend rest
  obtain ⟨a, first, left, leftLog⟩ := phase rest .first s prepared
  have p := retain first prepared (by decide +kernel)
  obtain ⟨b, second, right, rightLog⟩ := phase rest .second a p
  obtain ⟨c, packed, packedWords⟩ := ForwardHeadValues.concatenate rest (relabel forward.symm b)
    (source_memory (names := forward) (by decide +kernel) (keep second (by decide +kernel) left))
    (source_memory (names := forward) (by decide +kernel) right)
  let d := relabel forward c
  have pack := CandidateForwardSource.JoinValues.transport M b c packed
  obtain ⟨e, joined, logs⟩ := join rest d
    (keep pack (by decide +kernel) (keep second (by decide +kernel) leftLog))
    (keep pack (by decide +kernel) rightLog)
  have actualPacked : ForwardHeadValues.Packed d := target_memory (names := forward)
    (source := "candidate_vcat_2") (target := "candidate_vcat_2") (by decide +kernel) packedWords
  obtain ⟨f, projected, out⟩ := ForwardHeadValues.project rest (relabel forward.symm e)
    (source_memory (names := forward) (by decide +kernel) (keep joined (by decide +kernel) actualPacked))
    (source_memory (names := forward) (by decide +kernel)
      (keep (second.concat (pack.concat joined)) (by decide +kernel) p.keyHeads))
  have final := CandidateForwardSource.Heads.transport M e f projected
  exact ⟨relabel forward f, pin (first.concat (second.concat (pack.concat (joined.concat final)))) layout,
    target_memory (names := forward) (by decide +kernel) out, keep final (by decide +kernel) logs⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_dx.CandidateAttention
