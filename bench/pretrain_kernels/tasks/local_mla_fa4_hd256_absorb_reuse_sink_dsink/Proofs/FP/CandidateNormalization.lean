import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateNormalizationSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidatePackedLogits

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateNormalization

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits (logitCell)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (model rest) limits ((body.drop 329).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_2" 132096 logitCell := by
  let names := CandidateNormalizationSource.NormalizeFirst.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vmasked_fill_4" 131072 (fun j => fp (newCausalHDWord j)) :=
    source_memory (names := names) (source := "candidate_vmasked_fill_4") (by decide +kernel) score
  have raw : MemoryAs seed "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16) :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) sink
  obtain ⟨t, ran, words, logits⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits.first rest seed inputs raw
  exact ⟨relabel names t, CandidateNormalizationSource.NormalizeFirst.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vsoftmax") (by decide +kernel) words,
    target_memory (names := names) (target := "candidate_vcat_2") (by decide +kernel) logits⟩

#axiomsClean first

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (score : MemoryAs s "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)))
    (sink : MemoryAs s "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (model rest) limits ((body.drop 433).take 21) s t ∧
      MemoryAs t "candidate_vsoftmax_1" 132096 probabilityCell ∧ MemoryAs t "candidate_vcat_3" 132096 logitCell := by
  let names := CandidateNormalizationSource.NormalizeSecond.names
  let seed := relabel names.symm s
  have inputs : MemoryAs seed "candidate_vmasked_fill_5" 131072 (fun j => fp (newCausalHDWord j)) :=
    source_memory (names := names) (source := "candidate_vmasked_fill_5") (by decide +kernel) score
  have raw : MemoryAs seed "candidate_vto_copy_18" 8 (fun _ => bf negativeInf16) :=
    source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) sink
  obtain ⟨t, ran, words, logits⟩ := local_mla_fa4_hd256_absorb_sink_dsink.CandidatePackedLogits.second rest seed inputs raw
  exact ⟨relabel names t, CandidateNormalizationSource.NormalizeSecond.transport (model rest) s t ran,
    target_memory (names := names) (target := "candidate_vsoftmax_1") (by decide +kernel) words,
    target_memory (names := names) (target := "candidate_vcat_3") (by decide +kernel) logits⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateNormalization
