import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateValueCast

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateValueDot

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateNormalizationSource (target slice)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3200000

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev primitive (rest : Algebra Word) :=
  witnessRest (literalRest (withBf16Sums (withKeyWidth (withLog rest))))

namespace First

private def registers : List (RegName × RegName) :=
  [("r67_row", "r64_row"),
   ("r64_row", "r67_row"),
   ("r67_col", "r64_col"),
   ("r64_col", "r67_col"),
   ("r67_lane", "r64_lane"),
   ("r64_lane", "r67_lane"),
   ("r67_group", "r64_group"),
   ("r64_group", "r67_group"),
   ("r67_left", "r64_left"),
   ("r64_left", "r67_left"),
   ("r67_right", "r64_right"),
   ("r64_right", "r67_right"),
   ("r67_value", "r64_value"),
   ("r64_value", "r67_value")]

private def names : Renaming :=
  ⟨RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),
    (Equiv.swap ("candidate_vto_copy_25" : RegionName) "candidate_vto_copy_33").trans
      ((Equiv.swap ("candidate_vbmm_1" : RegionName) "candidate_vbmm_5").trans (Equiv.swap ("candidate_vbmm_3" : RegionName) "candidate_vbmm_7"))⟩

private theorem source :
    ProgramCorrespondence names (slice donor 346 4) (slice target 334 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_33" 131072 (fun i => bf (CandidateValueWeights.word i)))
    (value : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice target 334 4) s t ∧
      MemoryAs t "candidate_vbmm_7" 262144 (fun _ => bf plus16) := by
  obtain ⟨t, ran, observed⟩ :=
    local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueProducts.First.execute
      (primitive rest) (sourceBounds names limits) (relabel names.symm s)
      (source_memory (names := names) (source := "candidate_vto_copy_25") (by decide +kernel) weights)
      (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) value)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, source.transfer_trace (backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := "candidate_vbmm_7") (by decide +kernel) observed⟩

#axiomsClean execute
end First

namespace Second

private def registers : List (RegName × RegName) :=
  [("r80_row", "r76_row"),
   ("r76_row", "r80_row"),
   ("r80_col", "r76_col"),
   ("r76_col", "r80_col"),
   ("r80_lane", "r76_lane"),
   ("r76_lane", "r80_lane"),
   ("r80_group", "r76_group"),
   ("r76_group", "r80_group"),
   ("r80_left", "r76_left"),
   ("r76_left", "r80_left"),
   ("r80_right", "r76_right"),
   ("r76_right", "r80_right"),
   ("r80_value", "r76_value"),
   ("r76_value", "r80_value")]

private def names : Renaming :=
  ⟨RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),
    (Equiv.swap ("candidate_vto_copy_29" : RegionName) "candidate_vto_copy_36").trans
      ((Equiv.swap ("candidate_vbmm_5" : RegionName) "candidate_vbmm_9").trans (Equiv.swap ("candidate_vbmm_1" : RegionName) "candidate_vbmm_5"))⟩

private theorem source :
    ProgramCorrespondence names (slice donor 412 4) (slice target 401 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_36" 131072 (fun i => bf (CandidateValueWeights.word i)))
    (value : MemoryAs s "candidate_vbmm_5" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) limits (slice target 401 4) s t ∧
      MemoryAs t "candidate_vbmm_9" 262144 (fun _ => bf plus16) := by
  obtain ⟨t, ran, observed⟩ :=
    local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueProducts.Second.execute
      (primitive rest) (sourceBounds names limits) (relabel names.symm s)
      (source_memory (names := names) (source := "candidate_vto_copy_29") (by decide +kernel) weights)
      (source_memory (names := names) (source := "candidate_vbmm_1") (by decide +kernel) value)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, source.transfer_trace (backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (target := "candidate_vbmm_9") (by decide +kernel) observed⟩

#axiomsClean execute
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateValueDot
