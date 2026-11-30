import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilityGradientDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateScoreGradientSource.Later
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateScoreGradientSource.Earlier
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScoreGradient

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreGradientSource (targetBody slice limits names)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 7300000

attribute [local irreducible] Kernels.candidate relabel in
theorem later (rest : Algebra Word) (s : State Word)
    (upstream : Zero16 s "candidate_vmm_4" 524288)
    (values : Zero16 s "candidate_vbmm_1" 524288)
    (p : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits (slice targetBody 420 24) s t ∧
      Zero32 t "candidate_vsoftmax_backward_data" 132096 := by
  obtain ⟨t, ran, output⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ProbabilityGradient.execute
    rest .later (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vmm_4") (target := "candidate_vmm_4")
      (by decide +kernel) upstream)
    (source_memory (names := names) (source := "candidate_vbmm_1") (target := "candidate_vbmm_1")
      (by decide +kernel) values)
    (source_memory (names := names) (source := "candidate_vsoftmax_1") (target := "candidate_vsoftmax_1")
      (by decide +kernel) p)
  exact ⟨relabel names t, CandidateScoreGradientSource.Later.transport (model rest) s t ran,
    target_memory (names := names) (source := "candidate_vsoftmax_backward_data")
      (target := "candidate_vsoftmax_backward_data") (by decide +kernel) output⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem earlier (rest : Algebra Word) (s : State Word)
    (upstream : Zero16 s "candidate_vmm_4" 524288)
    (values : Zero16 s "candidate_vbmm_1" 524288)
    (p : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell) :
    ∃ t, Trace (model rest) limits (slice targetBody 477 24) s t ∧
      Zero32 t "candidate_vsoftmax_backward_data_1" 132096 := by
  obtain ⟨t, ran, output⟩ := local_mla_fa4_hd256_nonabsorb_sink_dsink.ProbabilityGradient.execute
    rest .earlier (relabel names.symm s)
    (source_memory (names := names) (source := "candidate_vmm_4") (target := "candidate_vmm_4")
      (by decide +kernel) upstream)
    (source_memory (names := names) (source := "candidate_vbmm_1") (target := "candidate_vbmm_1")
      (by decide +kernel) values)
    (source_memory (names := names) (source := "candidate_vsoftmax") (target := "candidate_vsoftmax")
      (by decide +kernel) p)
  exact ⟨relabel names t, CandidateScoreGradientSource.Earlier.transport (model rest) s t ran,
    target_memory (names := names) (source := "candidate_vsoftmax_backward_data_1")
      (target := "candidate_vsoftmax_backward_data_1") (by decide +kernel) output⟩

#axiomsClean later
#axiomsClean earlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateScoreGradient
