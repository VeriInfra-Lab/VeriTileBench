import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateLogits
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateProbability
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateNextScores
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateNextMask
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateNextOutput
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate30Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate31Step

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

theorem candidate_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b) (s : State Word)
    (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b
      VeriTile.Bench.PretrainKernels.local_fa4_mla_prefill.Kernels.candidate.surfaceBody s t ∧
      t.mem "out" 0=bf16Cell plus16 := by
  obtain ⟨s5,t0,a,b0,zero⟩ := candidatePrefix rest b fit s selected
  obtain ⟨s11,t6,logits,values⟩ := candidateLogits rest b fit s5 a b0 zero
  obtain ⟨s14,t12,wrote⟩ := candidateProbability rest b fit s11 logits values
  obtain ⟨s20,t15,f20⟩ := candidateNextScores rest b fit s14
  obtain ⟨s28,t21,f28⟩ := candidateNextMask rest b fit s20
  obtain ⟨s29,t29,f29⟩ := candidateNextOutput rest b fit s28
  have kept : s29.mem "candidate_vmm" 0=bf16Cell plus16 :=
    f29.trans (f28.trans (f20.trans wrote))
  obtain ⟨s30,t30⟩ := stepCandidate30 rest b fit s29
  have actual30 : s30=(runCandidate30 rest 1048576 s29).val :=
    resultOfRun t30 (by rw [←widthCandidate30_exact]; exact (runCandidate30 rest 1048576 s29).property)
  obtain ⟨s31,t31⟩ := stepCandidate31 rest b fit s30
  have actual31 : s31=(runCandidate31 rest 1048576 s30).val :=
    resultOfRun t31 (by rw [←widthCandidate31_exact]; exact (runCandidate31 rest 1048576 s30).property)
  have both : s30.mem "candidate_vcat" 0=bf16Cell plus16 := by
    rw [actual30]
    exact candidate_concat0 rest 1048576 s29 kept (by decide)
  refine ⟨s31,?_,?_⟩
  · rw [candidate_source]
    simpa only [List.append_assoc] using
      t0.concat (t6.concat (t12.concat (t15.concat (t21.concat (t29.concat (t30.trace.concat t31.trace))))))
  · rw [actual31]
    exact candidate_output0 rest 1048576 s30 both (by decide)

#axiomsClean candidate_run

end
end VeriTile.Triton.FP.FA4MLA.Prefill
