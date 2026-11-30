import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateScorePass
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.AttentionValues
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateAttentionValueSource.First
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateAttentionValueSource.Second
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.CandidateAttentionValueSource.Join

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateForward
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp newCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad.StandardPack (Head16 keep16)
open local_mla_fa4_absorb_sink_dsink.CandidateJoinedOutputs (lseCell)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateAttentionValueSource (names)
open NumericalModel (model scoreOperand)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 11500000
private abbrev body := Kernels.candidate.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n
private abbrev caps := WitnessInput.bounds
abbrev Joined (s : State Word) := MemoryAs s "candidate_vcat_5" 262144 (fun _ => bf plus16)
abbrev LogSums (s : State Word) := MemoryAs s "candidate_vcat_6" 2048 (fun i => lseCell (i / 8))
structure Ready (s : State Word) : Prop where
  packed : CandidatePacked.Ready s
  values : Joined s
  normalizers : LogSums s

private theorem first (rest : Algebra Word) (s : State Word)
    (q : Head16 s "candidate_vcat_3" 393216 Bool.true) (k : Head16 s "candidate_vcat_4" 393216 Bool.false)
    (values : CandidatePacked.Values s) :
    ∃ t, Trace (model rest) caps (part 327 67) s t ∧
      MemoryAs t "candidate_vbmm_9" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vlogsumexp_2" 1024 lseCell := by
  obtain ⟨a, casts, wideQ, wideK⟩ := CandidateScorePass.widen rest .first s q k
  obtain ⟨b, scored, logits⟩ := CandidateScorePass.scores rest .first a wideQ wideK
  obtain ⟨t, old, head, sums⟩ := AttentionValues.first (scoreOperand rest) (relabel names.symm b)
    (source_memory (names := names) (by decide +kernel) logits)
    (source_memory (names := names) (by decide +kernel) (keep (casts.concat scored) (by decide +kernel) values))
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  have valuesRun := CandidateAttentionValueSource.First.transport (model rest) b t old
  exact ⟨_, pin (casts.concat (scored.concat valuesRun)) (by rfl),
    target_memory (names := names) (by decide +kernel) head,
    target_memory (names := names) (by decide +kernel) sums⟩

private theorem second (rest : Algebra Word) (s : State Word)
    (q : Head16 s "candidate_vcat_3" 393216 Bool.true) (k : Head16 s "candidate_vcat_4" 393216 Bool.false)
    (values : CandidatePacked.Values s) :
    ∃ t, Trace (model rest) caps (part 394 67) s t ∧
      MemoryAs t "candidate_vbmm_11" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vlogsumexp_3" 1024 lseCell := by
  obtain ⟨a, casts, wideQ, wideK⟩ := CandidateScorePass.widen rest .second s q k
  obtain ⟨b, scored, logits⟩ := CandidateScorePass.scores rest .second a wideQ wideK
  obtain ⟨t, old, head, sums⟩ := AttentionValues.second (scoreOperand rest) (relabel names.symm b)
    (source_memory (names := names) (by decide +kernel) logits)
    (source_memory (names := names) (by decide +kernel) (keep (casts.concat scored) (by decide +kernel) values))
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at old
  rw [NumericalModel.scores rest] at old
  have valuesRun := CandidateAttentionValueSource.Second.transport (model rest) b t old
  exact ⟨_, pin (casts.concat (scored.concat valuesRun)) (by rfl),
    target_memory (names := names) (by decide +kernel) head,
    target_memory (names := names) (by decide +kernel) sums⟩
theorem execute (rest : Algebra Word) (s : State Word) (packed : CandidatePacked.Ready s) :
    ∃ t, Trace (model rest) caps (part 327 144) s t ∧ Ready t := by
  obtain ⟨a, firstRun, left, leftSums⟩ := first rest s packed.query packed.key packed.values
  obtain ⟨b, secondRun, right, rightSums⟩ := second rest a
    (keep16 firstRun (by decide +kernel) packed.query) (keep16 firstRun (by decide +kernel) packed.key)
    (keep firstRun (by decide +kernel) packed.values)
  obtain ⟨t, last, joined, sums⟩ := AttentionValues.join (scoreOperand rest) (relabel names.symm b)
    (source_memory (names := names) (by decide +kernel) (keep secondRun (by decide +kernel) left))
    (source_memory (names := names) (by decide +kernel) right)
    (source_memory (names := names) (by decide +kernel) (keep secondRun (by decide +kernel) leftSums))
    (source_memory (names := names) (by decide +kernel) rightSums)
  change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at last
  rw [NumericalModel.scores rest] at last
  have merged := CandidateAttentionValueSource.Join.transport (model rest) b t last
  have ran : Trace (model rest) caps (part 327 144) s (relabel names t) :=
    pin (firstRun.concat (secondRun.concat merged)) (by rfl)
  exact ⟨_, ran, ⟨⟨keep16 ran (by decide +kernel) packed.query, keep16 ran (by decide +kernel) packed.key,
    keep ran (by decide +kernel) packed.gradient, keep ran (by decide +kernel) packed.values,
    ⟨keep ran (by decide +kernel) packed.projected.query,
     keep ran (by decide +kernel) packed.projected.latent,
     keep ran (by decide +kernel) packed.projected.normalized,
     keep ran (by decide +kernel) packed.projected.keyHeads,
     keep ran (by decide +kernel) packed.projected.outputWeight⟩⟩,
    target_memory (names := names) (by decide +kernel) joined,
    target_memory (names := names) (by decide +kernel) sums⟩⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.CandidateForward
