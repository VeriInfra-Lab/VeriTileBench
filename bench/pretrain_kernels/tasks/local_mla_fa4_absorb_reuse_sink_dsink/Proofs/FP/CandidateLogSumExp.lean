import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateLogSumExp

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateNormalization (logitCell)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

private abbrev limits := ReferenceTransport.bounds
private abbrev surface := Kernels.candidate.surfaceBody
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp
  (backend logSumExp executeWithBounds)

abbrev word (i : Nat) : Cell Word :=
  fp (logSumExp ⟨i % 128, Nat.mod_lt _ (by decide)⟩)

theorem first (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vcat_2" 132096 logitCell) :
    ∃ t, Trace (backend rest) limits ((surface.drop 363).take 11) s t ∧
      MemoryAs t "candidate_vlogsumexp" 1024 word := by
  let names := CandidateSource.firstLogSumExpNames
  have input : names.regions "candidate_vcat_7" = "candidate_vcat_2" := by decide +kernel
  have output : names.regions "candidate_vlogsumexp_2" = "candidate_vlogsumexp" := by decide +kernel
  obtain ⟨t, ran, stored⟩ := executeWithBounds rest .first (relabel names.symm s)
    (sourceBounds names limits) (by decide +kernel) (by decide +kernel) (source_memory input logits)
  have checked := CandidateSource.firstLogSumExp.transfer (backend rest) limits s t ran.ran ran.safe
  exact ⟨relabel names t, ⟨checked.1, checked.2⟩, target_memory output stored⟩

theorem second (rest : Algebra Word) (s : State Word)
    (logits : MemoryAs s "candidate_vcat_3" 132096 logitCell) :
    ∃ t, Trace (backend rest) limits ((surface.drop 467).take 11) s t ∧
      MemoryAs t "candidate_vlogsumexp_1" 1024 word := by
  let names := CandidateSource.secondLogSumExpNames
  have input : names.regions "candidate_vcat_8" = "candidate_vcat_3" := by decide +kernel
  have output : names.regions "candidate_vlogsumexp_3" = "candidate_vlogsumexp_1" := by decide +kernel
  obtain ⟨t, ran, stored⟩ := executeWithBounds rest .second (relabel names.symm s)
    (sourceBounds names limits) (by decide +kernel) (by decide +kernel) (source_memory input logits)
  have checked := CandidateSource.secondLogSumExp.transfer (backend rest) limits s t ran.ran ran.safe
  exact ⟨relabel names t, ⟨checked.1, checked.2⟩, target_memory output stored⟩

#axiomsClean first
#axiomsClean second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.CandidateLogSumExp
