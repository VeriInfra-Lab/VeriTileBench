import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateBlock4
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateBlock10
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateBlock16
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateSuffix

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 28000000
set_option linter.unusedSimpArgs false


attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_candidate (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.candidate.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s3,t0,h0⟩ := candidate_prefix rest b c
  obtain ⟨s9,t1,h1⟩ := candidate_block4 rest b c s3 h0
  obtain ⟨s15,t2,h2⟩ := candidate_block10 rest b c s9 h1
  obtain ⟨s19,t3,h3⟩ := candidate_block16 rest b c s15 h2
  obtain ⟨out,t4,value⟩ := candidate_suffix rest b c s19 h3
  refine ⟨out,?_,value⟩
  rw [candidate_source]
  simpa only [candidate_prefix_code,candidate_block4_code,candidate_block10_code,
    candidate_block16_code,candidate_suffix_code,List.append_assoc] using
    t0.concat (t1.concat (t2.concat (t3.concat t4)))

#axiomsClean execute_candidate

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
