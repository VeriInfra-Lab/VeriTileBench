import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueProducts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateValueSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 16500000

private abbrev fromBody := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody

private theorem first_layout :
    (widthCandidate62 131072).surfaceBody ++ (fromBody.drop 346).take 4 =
    (fromBody.drop 341).take 9 := rfl

attribute [local irreducible] relabel runCandidate62 Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_2" 132096 probabilityCell)
    (value : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((body.drop 349).take 9) s t ∧
      MemoryAs t "candidate_vbmm_7" 262144 (fun _ => bf plus16) := by
  let names := CandidateValueSource.First.names
  let seed := relabel names.symm s
  let primitive := witnessRest (literalRest rest)
  let narrowed := runCandidate62 (projectionRest primitive) 131072 seed
  have narrowRun : Trace (model rest) former (widthCandidate62 131072).surfaceBody seed narrowed.val :=
    ⟨narrowed.property, safeCandidate62 (projectionRest primitive) 131072 seed former
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have probabilities : MemoryAs seed "candidate_vsoftmax" 132096 probabilityCell :=
    source_memory (names := names) (source := "candidate_vsoftmax") (by decide +kernel) probs
  have weights := local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.first (projectionRest primitive) 131072 seed probabilities
  have initialValues : MemoryAs seed "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) value
  have values : MemoryAs narrowed.val "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
    fun i live => (frameCandidate62 (projectionRest primitive) 131072 seed "candidate_vbmm_1" i
      (Or.inl (by decide))).trans (initialValues i live)
  obtain ⟨t, multiplied, word⟩ :=
    CandidateValueProducts.First.execute primitive former narrowed.val weights values
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t,
    CandidateValueSource.First.transport (model rest) s t (pin (narrowRun.concat multiplied) first_layout),
    target_memory (names := names) (target := "candidate_vbmm_7") (by decide +kernel) word⟩

#axiomsClean first

private theorem second_layout :
    (widthCandidate73 131072).surfaceBody ++ (fromBody.drop 412).take 4 =
    (fromBody.drop 407).take 9 := rfl

attribute [local irreducible] relabel runCandidate73 Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_3" 132096 probabilityCell)
    (value : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits ((body.drop 426).take 9) s t ∧
      MemoryAs t "candidate_vbmm_9" 262144 (fun _ => bf plus16) := by
  let names := CandidateValueSource.Second.names
  let seed := relabel names.symm s
  let primitive := witnessRest (literalRest rest)
  let narrowed := runCandidate73 (projectionRest primitive) 131072 seed
  have narrowRun : Trace (model rest) former (widthCandidate73 131072).surfaceBody seed narrowed.val :=
    ⟨narrowed.property, safeCandidate73 (projectionRest primitive) 131072 seed former
      (by decide +kernel) (by decide) (by decide +kernel)⟩
  have probabilities : MemoryAs seed "candidate_vsoftmax_1" 132096 probabilityCell :=
    source_memory (names := names) (source := "candidate_vsoftmax_1") (by decide +kernel) probs
  have weights := local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.second (projectionRest primitive) 131072 seed probabilities
  have initialValues : MemoryAs seed "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) value
  have values : MemoryAs narrowed.val "candidate_vbmm_1" 524288 (fun _ => bf plus16) :=
    fun i live => (frameCandidate73 (projectionRest primitive) 131072 seed "candidate_vbmm_1" i
      (Or.inl (by decide))).trans (initialValues i live)
  obtain ⟨t, multiplied, word⟩ :=
    CandidateValueProducts.Second.execute primitive former narrowed.val weights values
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t,
    CandidateValueSource.Second.transport (model rest) s t (pin (narrowRun.concat multiplied) second_layout),
    target_memory (names := names) (target := "candidate_vbmm_9") (by decide +kernel) word⟩

#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueExecution
