import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateValue
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Outputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate12Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate13Step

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

theorem candidate_probabilities (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (logits : ∀ j : Fin 256, s.mem "candidate_vmasked_fill" j.val=f32Cell candidateLogit) (zero : ValueZeros s) :
    ∃ t, Trace (model rest) b (candidate12.surfaceBody ++ candidate13.surfaceBody ++ candidate14.surfaceBody) s t ∧ t.mem "candidate_vmm" 0=bf16Cell plus16 := by
  obtain ⟨s12,t12⟩ := stepCandidate12 rest b fit s
  have actual12 : s12=(runCandidate12 rest 2048 s).val :=
    resultOfRun t12 (by rw [←widthCandidate12_exact]; exact (runCandidate12 rest 2048 s).property)
  obtain ⟨s13,t13⟩ := stepCandidate13 rest b fit s12
  have actual13 : s13=(runCandidate13 rest 2048 s12).val :=
    resultOfRun t13 (by rw [←widthCandidate13_exact]; exact (runCandidate13 rest 2048 s12).property)
  have prob (j : Fin 256) : s12.mem "candidate_vsoftmax" j.val=f32Cell candidateProbability := by
    rw [actual12]
    exact candidate_softmax_row rest 2048 s logits j (by have := j.isLt; omega)
  have weights : CandidateWeights s13 := by
    intro j
    rw [actual13]
    exact candidate_probability_bf16 rest 2048 s12 prob j (by have := j.isLt; omega)
  have zeros : ValueZeros s13 := by
    intro i
    rw [t13.frame "input3" i (Or.inl (by decide)),t12.frame "input3" i (Or.inl (by decide))]
    exact zero i
  obtain ⟨t,write,seen⟩ := execute_candidate_value rest b s13 weights zeros
    (fit "candidate_vto_copy_4" 2048 (by decide)) (fit "input3" 524288 (by decide))
    (fit "candidate_vmm" 4096 (by decide))
  exact ⟨t,t12.trace.concat (t13.trace.concat write),seen⟩

#axiomsClean candidate_probabilities
end
end VeriTile.Triton.FP.FA4MLA.Decode
