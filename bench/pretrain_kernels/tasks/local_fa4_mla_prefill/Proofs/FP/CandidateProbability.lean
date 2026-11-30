import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateValue
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original10Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate12Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate13Step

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

theorem candidateProbability (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (logits : ∀ j : Fin 128, s.mem "candidate_vmasked_fill" j.val=f32Cell (replacementLogit j)) (zero : ValueZeros s) :
    ∃ t, Trace (model rest) b (candidate12.surfaceBody ++ candidate13.surfaceBody ++ candidate14.surfaceBody) s t ∧
      t.mem "candidate_vmm" 0=bf16Cell plus16 := by
  obtain ⟨s12,t12⟩ := stepCandidate12 rest b fit s
  have actual12 : s12=(runCandidate12 rest 131072 s).val :=
    resultOfRun t12 (by rw [←widthCandidate12_exact]; exact (runCandidate12 rest 131072 s).property)
  obtain ⟨s13,t13⟩ := stepCandidate13 rest b fit s12
  have actual13 : s13=(runCandidate13 rest 131072 s12).val :=
    resultOfRun t13 (by rw [←widthCandidate13_exact]; exact (runCandidate13 rest 131072 s12).property)
  have prob : ∀ j : Fin 128, s12.mem "candidate_vsoftmax" j.val=f32Cell (if j.val=0 then one32 else zero32) := by
    intro j
    rw [actual12]
    exact candidate_softmax_row rest 131072 s logits j (by have := j.isLt; omega)
  have weights : CandidateWeights s13 := by
    intro j
    rw [actual13]
    exact candidate_probability_bf16 rest 131072 s12 prob j (by have := j.isLt; omega)
  have zeros : ValueZeros s13 := by
    intro i
    rw [t13.frame "input3" i (Or.inl (by decide)),t12.frame "input3" i (Or.inl (by decide))]
    exact zero i
  obtain ⟨t,write,seen⟩ := execute_candidate_value rest b s13 weights zeros
    (fit "candidate_vto_copy_4" 131072 (by decide)) (fit "input3" 131072 (by decide)) (fit "candidate_vmm" 524288 (by decide))
  exact ⟨t,t12.trace.concat (t13.trace.concat write),seen⟩

#axiomsClean candidateProbability

end
end VeriTile.Triton.FP.FA4MLA.Prefill
