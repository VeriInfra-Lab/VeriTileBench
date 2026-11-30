import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate21Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate22Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate23Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate24Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate25Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate26Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate27Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate28Step

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidateNextMask (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody) s t ∧
      t.mem "candidate_vmm" 0 = s.mem "candidate_vmm" 0 := by
  obtain ⟨s21,t21⟩ := stepCandidate21 rest b fit s
  obtain ⟨s22,t22⟩ := stepCandidate22 rest b fit s21
  obtain ⟨s23,t23⟩ := stepCandidate23 rest b fit s22
  obtain ⟨s24,t24⟩ := stepCandidate24 rest b fit s23
  obtain ⟨s25,t25⟩ := stepCandidate25 rest b fit s24
  obtain ⟨s26,t26⟩ := stepCandidate26 rest b fit s25
  obtain ⟨s27,t27⟩ := stepCandidate27 rest b fit s26
  obtain ⟨s28,t28⟩ := stepCandidate28 rest b fit s27
  refine ⟨s28,t21.trace.concat (t22.trace.concat (t23.trace.concat (t24.trace.concat (t25.trace.concat (t26.trace.concat (t27.trace.concat (t28.trace))))))),?_⟩
  rw [t28.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t27.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t26.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t25.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t24.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t23.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t22.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t21.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidateNextMask

end
end VeriTile.Triton.FP.FA4MLA.Prefill
