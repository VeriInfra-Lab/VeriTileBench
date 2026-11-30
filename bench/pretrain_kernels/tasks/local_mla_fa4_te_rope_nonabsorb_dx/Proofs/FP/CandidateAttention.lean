import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateKeyReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidatePacked
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.CandidateAttentionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.DonorCandidateProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open StandardPack (keep16)
open DonorCandidateScores (at_query)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

abbrev names := CandidateAttentionSource.names
private abbrev src := CandidateAttentionSource.donor
private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.candidate.surfaceBody

private theorem layout :
    (src.drop 274).take 36 ++ (src.drop 310).take 76 = (src.drop 274).take 112 := rfl

attribute [local irreducible] relabel in
theorem after_packing (rest : Algebra Word) (s : State Word) (data : CandidatePacked.Ready s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (Models.candidateBackend rest) BufferBounds.bounds
      ((body.drop 319).take 112) s (relabel names t) ∧ DonorCandidateProbabilities.Ready t ∧
      CandidateKeyReadback.Keys (relabel names t) := by
  let seed := relabel names.symm s
  let cfg := local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward.configured (Models.candidateDonor rest)
  have q := at_query (m := names.symm) (by decide +kernel :
    names.symm.regions "candidate_vcat_2" = "candidate_vcat_2") data.queries
  have k := at_query (m := names.symm) (by decide +kernel :
    names.symm.regions "candidate_vcat_3" = "candidate_vcat_3") data.keys
  obtain ⟨a, scores, wide, logits⟩ := DonorCandidateScores.first rest seed q k
  have prepared : DonorCandidateProbabilities.Scores a :=
    ⟨logits,
     keep scores (by decide +kernel)
       (source_memory (names := names) (by decide +kernel : names.regions "candidate_vbmm_1" = "candidate_vbmm_3") data.values),
     keep16 scores (by decide +kernel) q, keep16 scores (by decide +kernel) k,
     keep scores (by decide +kernel) (source_memory (names := names) (by decide +kernel) data.weights),
     keep scores (by decide +kernel) (source_memory (names := names) (by decide +kernel) data.normalizedKey),
     wide⟩
  obtain ⟨t, run, available⟩ := DonorCandidateProbabilities.execute cfg a prepared
    (keep scores (by decide +kernel) (source_memory (names := names) (by decide +kernel) gradient))
  rw [← Models.candidate_donor rest] at scores
  have donor := pin (scores.concat run) layout
  rw [Models.candidate_donor rest] at donor
  have checked := CandidateAttentionSource.execute (Models.candidateBackend rest) s t donor
  have widened := CandidateKeyReadback.read (primitive (withKeyWidth (Models.candidateSeed rest))) s
    (relabel names t) data.keys checked
  exact ⟨t,checked,available,widened⟩

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (Models.candidateBackend rest) BufferBounds.bounds (body.take 431)
      s (relabel names t) ∧ DonorCandidateProbabilities.Ready t ∧
      CandidateKeyReadback.Keys (relabel names t) := by
  obtain ⟨a, front, data⟩ := CandidatePacked.execute rest s input
  obtain ⟨t, tail, out, keys⟩ := after_packing rest a data (keep front (by decide +kernel) gradient)
  exact ⟨t, concatenate_prefix (body := body) (offset := 319) (count := 112) front tail,out,keys⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateAttention
