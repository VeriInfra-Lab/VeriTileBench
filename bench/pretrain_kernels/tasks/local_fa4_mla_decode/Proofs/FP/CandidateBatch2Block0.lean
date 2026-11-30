import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate32Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate35Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate30Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate31Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate33Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate34Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate36Step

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

theorem candidate_batch2_block0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody ++ candidate35.surfaceBody ++ candidate36.surfaceBody) s t ∧ t.mem "candidate_vmm" 0=s.mem "candidate_vmm" 0 := by
  obtain ⟨s30,t30⟩ := stepCandidate30 rest b fit s
  obtain ⟨s31,t31⟩ := stepCandidate31 rest b fit s30
  obtain ⟨s32,t32,f32⟩ := execute_candidate32_grouped rest b fit s31
  obtain ⟨s33,t33⟩ := stepCandidate33 rest b fit s32
  obtain ⟨s34,t34⟩ := stepCandidate34 rest b fit s33
  obtain ⟨s35,t35,f35⟩ := execute_candidate35_grouped rest b fit s34
  obtain ⟨s36,t36⟩ := stepCandidate36 rest b fit s35
  refine ⟨s36,t30.trace.concat (t31.trace.concat (t32.concat (t33.trace.concat (t34.trace.concat (t35.concat (t36.trace)))))),?_⟩
  rw [t36.frame "candidate_vmm" 0 (Or.inl (by decide)),
    f35 "candidate_vmm" 0 (by decide),
    t34.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t33.frame "candidate_vmm" 0 (Or.inl (by decide)),
    f32 "candidate_vmm" 0 (by decide),
    t31.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t30.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidate_batch2_block0
end
end VeriTile.Triton.FP.FA4MLA.Decode
