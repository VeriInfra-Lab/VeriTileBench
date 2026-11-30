import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightPreludeSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightPreludeSource.Projections
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightPreludeSource.AnglesAndQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.WeightPreludeSource.Keys
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_wgrad.Proofs.FP.SeparatedAttentionSource.Absorb
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PreparedRotations
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent keyWeight)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand rotaryOperand)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
private abbrev f := local_mla_fa4_te_rope_absorb_wgrad.CandidateForward.names
private abbrev body := Kernels.candidate.surfaceBody
abbrev machine (rest : Algebra Word) := FP.NonAbsorbWideScore.witnessRest
  (local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth (local_mla_fa4_absorb_dx.CandidateScores.argument (scoreOperand rest)))
abbrev contents (s : State Word) := MemoryAs s "candidate_vbmm_2" 1048576 local_mla_fa4_absorb_fwd.AbsorbedQuery.outputWord
structure Fields (s : State Word) : Prop where
  q : ZeroMemory s "candidate_vadd_4" 131072
  k : ZeroMemory s "candidate_vadd_5" 16384
  query : MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  normalized : MemoryAs s "candidate_vto_copy_24" 131072 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_20" 1048576 (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  rawKey : MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (FP.NonAbsorbWideScore.initialLatent (decide (i % 576 < 512))))

private theorem zero_at {s : State Word} {a b : RegionName} {n : Nat}
    (same : f.regions a = b) (data : ZeroMemory s a n) : ZeroMemory (relabel f s) b n := by
  intro i hi
  obtain ⟨sign, word⟩ := data i hi
  exact ⟨sign, same ▸ (relabel_mem f s a i).trans word⟩

private theorem first (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) local_mla_fa4_te_rope_absorb_wgrad.WitnessInput.bounds (local_mla_fa4_te_rope_absorb_wgrad.Kernels.candidate.surfaceBody.take 301) s t ∧ Fields t := by
  obtain ⟨a, base, operands⟩ := local_mla_fa4_te_rope_absorb_wgrad.CandidateForward.initial rest s input
  let cfg := local_mla_fa4_te_rope_nonabsorb_wgrad.Models.candidateSeed (rotaryOperand rest)
  obtain ⟨t, rotated, words⟩ := local_mla_fa4_te_rope_absorb_dx.CandidateRotationTrace.execute cfg (relabel f.symm a) operands
  open local_mla_fa4_te_rope_absorb_wgrad.CandidateForwardSource in
    have layout : slice donorBody 186 70 ++ slice donorBody 256 45 = slice donorBody 186 115 := rfl
    have run := transfer (model rest) _ _ a t (join RotateQuery.correspondence RotateKey.correspondence)
      (FP.AbsorbCandidateBounds.append (RotateQuery.bounded _) (RotateKey.bounded _)) (pin rotated layout.symm)
    exact ⟨_, pin (base.concat run) (by rfl), ⟨zero_at (by decide +kernel) words.queryRotation,
      zero_at (by decide +kernel) words.keyRotation, target_memory (names := f) (by decide +kernel) words.projected.query,
      target_memory (names := f) (by decide +kernel) words.projected.normalized,
      target_memory (names := f) (by decide +kernel) words.projected.keyHeads,
      target_memory (names := f) (by decide +kernel) words.projected.outputWeight,
      target_memory (names := f) (by decide +kernel) words.projected.latent⟩⟩

private theorem prefixRun (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) WitnessInput.bounds (body.take 301) s t ∧ Fields t := by
  open WeightPreludeSource in
    obtain ⟨t, work, fields⟩ := first rest s input
    have left : relabel names.symm s = s := by cases s <;> rfl
    have right : relabel names t = t := by cases t <;> rfl
    have layout : slice donorBody 0 80 ++ (slice donorBody 80 106 ++ (slice donorBody 186 70 ++ slice donorBody 256 45)) = donorBody.take 301 := rfl
    have actual := transfer (model rest) _ _ s t
      (join Weights.correspondence (join Projections.correspondence (join AnglesAndQuery.correspondence Keys.correspondence)))
      (FP.AbsorbCandidateBounds.append (Weights.bounded _) (FP.AbsorbCandidateBounds.append (Projections.bounded _)
        (FP.AbsorbCandidateBounds.append (AnglesAndQuery.bounded _) (Keys.bounded _)))) (left.symm ▸ pin work layout.symm)
    exact ⟨t, right ▸ pin actual (by rfl), fields⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (model rest) WitnessInput.bounds (body.take 305) s t ∧ Fields t ∧ contents t := by
  obtain ⟨a, front, data⟩ := prefixRun rest s input
  open SeparatedAttentionSource in
    obtain ⟨t, product, words, _⟩ := local_mla_fa4_absorb_fwd.AbsorbedQuery.execute (machine rest) former (relabel names.symm a)
      (source_memory (names := names) (by decide +kernel) data.query) (source_memory (names := names) (by decide +kernel) data.keyHeads)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change Trace (local_mla_fa4_absorb_dx.CandidateScores.backend (scoreOperand rest)) _ _ _ _ at product
    rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at product
    have ran := Absorb.transport (model rest) a t product
    exact ⟨_, pin (front.concat ran) (by rfl), ⟨zero_keep ran (by decide +kernel) data.q,
      zero_keep ran (by decide +kernel) data.k, keep ran (by decide +kernel) data.query,
      keep ran (by decide +kernel) data.normalized, keep ran (by decide +kernel) data.keyHeads,
      keep ran (by decide +kernel) data.outputWeight, keep ran (by decide +kernel) data.rawKey⟩,
      target_memory (names := names) (by decide +kernel) words⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_wgrad.PreparedRotations
