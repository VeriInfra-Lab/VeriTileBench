import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate59Frame
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate52Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate53Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate54Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate55Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate56Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate57Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate58Step

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_batch3_block1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate52.surfaceBody ++ candidate53.surfaceBody ++ candidate54.surfaceBody ++ candidate55.surfaceBody ++ candidate56.surfaceBody ++ candidate57.surfaceBody ++ candidate58.surfaceBody ++ candidate59.surfaceBody) s t ∧ t.mem "candidate_vmm" 0=s.mem "candidate_vmm" 0 := by
  obtain ⟨s52,t52⟩ := stepCandidate52 rest b fit s
  obtain ⟨s53,t53⟩ := stepCandidate53 rest b fit s52
  obtain ⟨s54,t54⟩ := stepCandidate54 rest b fit s53
  obtain ⟨s55,t55⟩ := stepCandidate55 rest b fit s54
  obtain ⟨s56,t56⟩ := stepCandidate56 rest b fit s55
  obtain ⟨s57,t57⟩ := stepCandidate57 rest b fit s56
  obtain ⟨s58,t58⟩ := stepCandidate58 rest b fit s57
  obtain ⟨s59,t59,f59⟩ := execute_candidate59 rest b fit s58
  refine ⟨s59,t52.trace.concat (t53.trace.concat (t54.trace.concat (t55.trace.concat (t56.trace.concat (t57.trace.concat (t58.trace.concat (t59))))))),?_⟩
  rw [f59 "candidate_vmm" 0 (by decide),
    t58.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t57.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t56.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t55.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t54.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t53.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t52.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidate_batch3_block1
end
end VeriTile.Triton.FP.FA4MLA.Decode
