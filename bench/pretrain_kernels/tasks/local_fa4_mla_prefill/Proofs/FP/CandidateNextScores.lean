import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate17Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate20Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate15Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate16Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate18Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate19Step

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

theorem candidateNextScores (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody ++ candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody) s t ∧
      t.mem "candidate_vmm" 0 = s.mem "candidate_vmm" 0 := by
  obtain ⟨s15,t15⟩ := stepCandidate15 rest b fit s
  obtain ⟨s16,t16⟩ := stepCandidate16 rest b fit s15
  obtain ⟨s17,t17,f17⟩ := execute_candidate17_grouped rest b fit s16
  obtain ⟨s18,t18⟩ := stepCandidate18 rest b fit s17
  obtain ⟨s19,t19⟩ := stepCandidate19 rest b fit s18
  obtain ⟨s20,t20,f20⟩ := execute_candidate20_grouped rest b fit s19
  refine ⟨s20,t15.trace.concat (t16.trace.concat (t17.concat (t18.trace.concat (t19.trace.concat (t20))))),?_⟩
  rw [f20 "candidate_vmm" 0 (by decide),
    t19.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t18.frame "candidate_vmm" 0 (Or.inl (by decide)),
    f17 "candidate_vmm" 0 (by decide),
    t16.frame "candidate_vmm" 0 (Or.inl (by decide)),
    t15.frame "candidate_vmm" 0 (Or.inl (by decide))]

#axiomsClean candidateNextScores

end
end VeriTile.Triton.FP.FA4MLA.Prefill
