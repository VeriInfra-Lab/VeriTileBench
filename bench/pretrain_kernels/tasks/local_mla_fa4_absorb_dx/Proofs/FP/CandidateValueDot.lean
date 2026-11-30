import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateValueCast
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateValueProducts

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateValueDot

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateValueWeights (word)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateNormalizationSource (target slice)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 4200000

private abbrev donor := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
private abbrev limits := WitnessBounds.bounds
private abbrev machine (rest : Algebra Word) := witnessRest (withKeyWidth (CandidateScores.argument rest))

namespace First

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r63_row", "r64_row"),
      ("r63_col", "r64_col"),
      ("r63_lane", "r64_lane"),
      ("r63_group", "r64_group"),
      ("r63_left", "r64_left"),
      ("r63_right", "r64_right"),
      ("r63_value", "r64_value")]
  let memory : List (RegionName × RegionName) :=
    [("candidate_vto_copy_22", "candidate_vto_copy_32"),
      ("candidate_vbmm_1", "candidate_vbmm_5"),
      ("candidate_vbmm_3", "candidate_vbmm_7")]
  ⟨registers.foldl (fun t p => t.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    memory.foldl (fun t p => t.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem source :
    ProgramCorrespondence names (slice donor 326 4) (slice target 334 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_32" 131072 (fun i => bf (word i)))
    (values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice target 334 4) s t ∧
      MemoryAs t "candidate_vbmm_7" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_absorb_sink_dsink.CandidateValueProducts.First.execute
    (machine rest) (sourceBounds names limits) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vto_copy_22") (target := "candidate_vto_copy_32") (by decide +kernel) weights)
    (source_memory (names := names) (source := "candidate_vbmm_1") (target := "candidate_vbmm_5") (by decide +kernel) values)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, source.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (source := "candidate_vbmm_3") (target := "candidate_vbmm_7") (by decide +kernel) observed⟩

#axiomsClean execute
end First

namespace Second

private def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r74_row", "r76_row"),
      ("r74_col", "r76_col"),
      ("r74_lane", "r76_lane"),
      ("r74_group", "r76_group"),
      ("r74_left", "r76_left"),
      ("r74_right", "r76_right"),
      ("r74_value", "r76_value")]
  let memory : List (RegionName × RegionName) :=
    [("candidate_vto_copy_25", "candidate_vto_copy_35"),
      ("candidate_vbmm_1", "candidate_vbmm_5"),
      ("candidate_vbmm_1", "candidate_vbmm_9")]
  ⟨registers.foldl (fun t p => t.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    memory.foldl (fun t p => t.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private theorem source :
    ProgramCorrespondence names (slice donor 382 4) (slice target 401 4) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (weights : MemoryAs s "candidate_vto_copy_35" 131072 (fun i => bf (word i)))
    (values : MemoryAs s "candidate_vbmm_5" 262144 (fun _ => bf plus16)) :
    ∃ t, Trace (CandidateScores.backend rest) limits (slice target 401 4) s t ∧
      MemoryAs t "candidate_vbmm_9" 131072 (fun _ => bf plus16) := by
  obtain ⟨t, ran, observed⟩ := local_mla_fa4_absorb_sink_dsink.CandidateValueProducts.Second.execute
    (machine rest) (sourceBounds names limits) (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vto_copy_25") (target := "candidate_vto_copy_35") (by decide +kernel) weights)
    (source_memory (names := names) (source := "candidate_vbmm_1") (target := "candidate_vbmm_5") (by decide +kernel) values)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨relabel names t, source.transfer_trace (CandidateScores.backend rest) limits s t ran.ran ran.safe,
    target_memory (names := names) (source := "candidate_vbmm_5") (target := "candidate_vbmm_9") (by decide +kernel) observed⟩

#axiomsClean execute
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateValueDot
