import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalBlock4
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalBlock10
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalBlock12
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalSuffix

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
theorem execute_original (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.original.surfaceBody sample t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  obtain ⟨s3,t0,h0,r0⟩ := original_prefix rest b c
  obtain ⟨s9,t1,h1,r1⟩ := original_block4 rest b c s3 h0 r0
  obtain ⟨s11,t2,h2,r2,head⟩ := original_block10 rest b c s9 h1 r1
  obtain ⟨s17,t3,h3,matched⟩ := original_block12 rest b c s11 h2 r2 head
  obtain ⟨out,t4,value⟩ := original_suffix rest b c s17 h3 matched
  refine ⟨out,?_,value⟩
  rw [original_source]
  simpa only [original_prefix_code,original_block4_code,original_block10_code,
    original_block12_code,original_suffix_code,List.append_assoc] using
    t0.concat (t1.concat (t2.concat (t3.concat t4)))

#axiomsClean execute_original

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
