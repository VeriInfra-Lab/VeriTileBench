import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate47Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate50Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate45Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate46Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate48Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate49Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate51Step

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

theorem candidate_batch3_block0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate45.surfaceBody ++ candidate46.surfaceBody ++ candidate47.surfaceBody ++ candidate48.surfaceBody ++ candidate49.surfaceBody ++ candidate50.surfaceBody ++ candidate51.surfaceBody) s t ∧ t.mem "candidate_vmm" 0=s.mem "candidate_vmm" 0 := by
  obtain ⟨s45,t45⟩ := stepCandidate45 rest b fit s
  obtain ⟨s46,t46⟩ := stepCandidate46 rest b fit s45
  obtain ⟨s47,t47,f47⟩ := execute_candidate47_grouped rest b fit s46
  obtain ⟨s48,t48⟩ := stepCandidate48 rest b fit s47
  obtain ⟨s49,t49⟩ := stepCandidate49 rest b fit s48
  obtain ⟨s50,t50,f50⟩ := execute_candidate50_grouped rest b fit s49
  obtain ⟨s51,t51⟩ := stepCandidate51 rest b fit s50
  refine ⟨s51,t45.trace.concat (t46.trace.concat (t47.concat (t48.trace.concat (t49.trace.concat (t50.concat (t51.trace)))))),?_⟩
  rw [t51.frame "candidate_vmm" 0 (Or.inl (by decide)),
    f50 "candidate_vmm" 0 (by decide),
    t49.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t48.frame "candidate_vmm" 0 (Or.inl (by decide)),
    f47 "candidate_vmm" 0 (by decide),
    t46.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t45.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidate_batch3_block0
end
end VeriTile.Triton.FP.FA4MLA.Decode
