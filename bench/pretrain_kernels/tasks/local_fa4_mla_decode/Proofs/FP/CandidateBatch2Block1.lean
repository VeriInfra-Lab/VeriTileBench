import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate44Frame
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate37Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate38Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate39Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate40Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate41Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate42Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate43Step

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

theorem candidate_batch2_block1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody ++ candidate42.surfaceBody ++ candidate43.surfaceBody ++ candidate44.surfaceBody) s t ∧ t.mem "candidate_vmm" 0=s.mem "candidate_vmm" 0 := by
  obtain ⟨s37,t37⟩ := stepCandidate37 rest b fit s
  obtain ⟨s38,t38⟩ := stepCandidate38 rest b fit s37
  obtain ⟨s39,t39⟩ := stepCandidate39 rest b fit s38
  obtain ⟨s40,t40⟩ := stepCandidate40 rest b fit s39
  obtain ⟨s41,t41⟩ := stepCandidate41 rest b fit s40
  obtain ⟨s42,t42⟩ := stepCandidate42 rest b fit s41
  obtain ⟨s43,t43⟩ := stepCandidate43 rest b fit s42
  obtain ⟨s44,t44,f44⟩ := execute_candidate44 rest b fit s43
  refine ⟨s44,t37.trace.concat (t38.trace.concat (t39.trace.concat (t40.trace.concat (t41.trace.concat (t42.trace.concat (t43.trace.concat (t44))))))),?_⟩
  rw [f44 "candidate_vmm" 0 (by decide),
    t43.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t42.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t41.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t40.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t39.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t38.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t37.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidate_batch2_block1
end
end VeriTile.Triton.FP.FA4MLA.Decode
