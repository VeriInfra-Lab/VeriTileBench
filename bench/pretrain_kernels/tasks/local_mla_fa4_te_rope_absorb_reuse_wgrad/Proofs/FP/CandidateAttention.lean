import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.RotaryProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.LogWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.AttentionWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SeparatedAttentionSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SeparatedAttentionSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.LogarithmsSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.LogarithmsSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.LogarithmsSource.Merge
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.CandidateAttention
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (Sequence)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_lseonly_dx
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14500000
private abbrev caps := WitnessInput.bounds
private abbrev part (a n : Nat) := (Kernels.candidate.surfaceBody.drop a).take n
private abbrev f := SeparatedAttentionSource.names
private abbrev g := LogarithmsSource.names
private abbrev origin := RotaryProducts.start
abbrev heads (s : State Word) := MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)
abbrev normalizers (s : State Word) := MemoryAs s "candidate_vcat_3" 2048 (fun i => lseCell (i / 8))
abbrev latent (s : State Word) := MemoryAs s "candidate_vto_copy_24" 131072 (fun _ => bf keyLatent)

private theorem values (rest : Algebra Word) (seq : Sequence) (s : State Word) (input : RotaryProducts.Result seq s)
    (query : PreparedRotations.contents s) (key : latent s) :
    ∃ t, Trace (model rest) caps (part (origin seq + 14) 69) s t ∧ ForwardValueDots.Result t seq ∧ ForwardProbabilities.Logits seq t := by
  cases seq
  · obtain ⟨t, work, weights, logits⟩ := AttentionWords.first (scoreOperand rest) (relabel f.symm s)
      (source_memory (names := f) (by decide +kernel) input) (source_memory (names := f) (by decide +kernel) query)
      (source_memory (names := f) (by decide +kernel) key)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at work
    exact ⟨_, SeparatedAttentionSource.First.transport _ s t work,
      target_memory (names := f) (by decide +kernel) weights, target_memory (names := f) (by decide +kernel) logits⟩
  · obtain ⟨t, work, weights, logits⟩ := AttentionWords.second (scoreOperand rest) (relabel f.symm s)
      (source_memory (names := f) (by decide +kernel) input) (source_memory (names := f) (by decide +kernel) query)
      (source_memory (names := f) (by decide +kernel) key)
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at work
    exact ⟨_, SeparatedAttentionSource.Second.transport _ s t work,
      target_memory (names := f) (by decide +kernel) weights, target_memory (names := f) (by decide +kernel) logits⟩

private theorem logarithm (rest : Algebra Word) (seq : Sequence) (s : State Word) (scores : ForwardProbabilities.Logits seq s) :
    ∃ t, Trace (model rest) caps (part (origin seq + 83) 11) s t ∧ MemoryAs t (LogWords.logPort seq) 1024 lseCell := by
  obtain ⟨t, work, logs⟩ := LogWords.logarithm (scoreOperand rest) seq (relabel g.symm s)
    (source_memory (names := g) (by cases seq <;> decide +kernel) scores)
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at work
  refine ⟨_, ?_, target_memory (names := g) (by cases seq <;> decide +kernel) logs⟩
  cases seq
  · exact LogarithmsSource.First.transport _ s t work
  · exact LogarithmsSource.Second.transport _ s t work

theorem half (rest : Algebra Word) (seq : Sequence) (s : State Word)
    (q : ZeroMemory s "candidate_vadd_4" 131072) (k : ZeroMemory s "candidate_vadd_5" 16384)
    (query : PreparedRotations.contents s) (key : latent s) :
    ∃ t, Trace (model rest) caps (part (origin seq) 94) s t ∧
      ForwardValueDots.Result t seq ∧ MemoryAs t (LogWords.logPort seq) 1024 lseCell := by
  obtain ⟨a, rotate, score⟩ := RotaryProducts.execute rest seq s q k
  obtain ⟨b, product, value, masked⟩ := values rest seq a score
    (keep rotate (by cases seq <;> decide +kernel) query) (keep rotate (by cases seq <;> decide +kernel) key)
  obtain ⟨t, summed, logs⟩ := logarithm rest seq b masked
  exact ⟨t, pin (rotate.concat (product.concat summed)) (by cases seq <;> rfl),
    keep summed (by cases seq <;> decide +kernel) value, logs⟩

theorem execute (rest : Algebra Word) (s : State Word) (fields : PreparedRotations.Fields s)
    (absorbed : PreparedRotations.contents s) :
    ∃ t, Trace (model rest) caps (part 305 202) s t ∧ heads t ∧ normalizers t := by
  obtain ⟨a, first, v, l⟩ := half rest .first s fields.q fields.k absorbed fields.normalized
  obtain ⟨b, second, w, m⟩ := half rest .second a (zero_keep first (by decide +kernel) fields.q)
    (zero_keep first (by decide +kernel) fields.k) (keep first (by decide +kernel) absorbed) (keep first (by decide +kernel) fields.normalized)
  obtain ⟨t, joined, out, logs⟩ := LogWords.merge (scoreOperand rest) (relabel g.symm b)
    (source_memory (names := g) (by decide +kernel) (keep second (by decide +kernel) v))
    (source_memory (names := g) (by decide +kernel) w)
    (source_memory (names := g) (by decide +kernel) (keep second (by decide +kernel) l))
    (source_memory (names := g) (by decide +kernel) m)
    (source_memory (names := g) (by decide +kernel) (keep (first.concat second) (by decide +kernel) fields.keyHeads))
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at joined
  have actual := LogarithmsSource.Merge.transport _ b t joined
  exact ⟨_, pin (first.concat (second.concat actual)) (by rfl),
    target_memory (names := g) (by decide +kernel) out, target_memory (names := g) (by decide +kernel) logs⟩
#axiomsClean half
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.CandidateAttention
