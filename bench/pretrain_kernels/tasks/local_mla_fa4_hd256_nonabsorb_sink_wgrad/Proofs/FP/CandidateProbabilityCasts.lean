import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateFrontSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueWeights

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateProbabilityCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkOutput
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open CandidateFrontSource (targetBody slice limits)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private def firstNames : Renaming :=
  ⟨Equiv.refl _, Equiv.swap ("candidate_vto_copy_25" : RegionName) "candidate_vto_copy_26"⟩

private def secondNames : Renaming :=
  ⟨(Equiv.swap ("r79_z" : RegName) "r78_z").trans
      (Equiv.swap "r79_value" "r78_value"),
    Equiv.swap ("candidate_vto_copy_29" : RegionName) "candidate_vto_copy_30"⟩

private theorem source_first : ProgramCorrespondence firstNames
    (widthCandidate62 131072).surfaceBody (slice targetBody 341 5) := by
  prove_reduction_correspondence

private theorem source_second : ProgramCorrespondence secondNames
    (widthCandidate73 131072).surfaceBody (slice targetBody 403 5) := by
  prove_reduction_correspondence

abbrev Weights (s : State Word) (region : RegionName) : Prop :=
  MemoryAs s region 131072 (fun i => bf (word i))

attribute [local irreducible] Kernels.candidate relabel runCandidate62 in
theorem first (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits (slice targetBody 341 5) s t ∧
      Weights t "candidate_vto_copy_26" := by
  let names := firstNames
  let seed := relabel names.symm s
  let primitive := projectionRest (witnessRest (literalRest rest))
  let t := runCandidate62 primitive 131072 seed
  have readback := local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.first primitive 131072 seed
    (source_memory (names := names) (source := "candidate_vsoftmax") (target := "candidate_vsoftmax")
      (by decide +kernel) probs)
  have safe := safeCandidate62 primitive 131072 seed (sourceBounds names limits)
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  exact ⟨relabel names t.val, source_first.transfer_trace (model rest) limits s t.val t.property safe,
    target_memory (names := names) (source := "candidate_vto_copy_25") (target := "candidate_vto_copy_26")
      (by decide +kernel) readback⟩

attribute [local irreducible] Kernels.candidate relabel runCandidate73 in
theorem second (rest : Algebra Word) (s : State Word)
    (probs : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits (slice targetBody 403 5) s t ∧
      Weights t "candidate_vto_copy_30" := by
  let names := secondNames
  let seed := relabel names.symm s
  let primitive := projectionRest (witnessRest (literalRest rest))
  let t := runCandidate73 primitive 131072 seed
  have readback := local_mla_fa4_absorb_sink_dsink.CandidateValueWeights.second primitive 131072 seed
    (source_memory (names := names) (source := "candidate_vsoftmax_1") (target := "candidate_vsoftmax_1")
      (by decide +kernel) probs)
  have safe := safeCandidate73 primitive 131072 seed (sourceBounds names limits)
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  exact ⟨relabel names t.val, source_second.transfer_trace (model rest) limits s t.val t.property safe,
    target_memory (names := names) (source := "candidate_vto_copy_29") (target := "candidate_vto_copy_30")
      (by decide +kernel) readback⟩

#axiomsClean first
#axiomsClean second
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateProbabilityCasts
