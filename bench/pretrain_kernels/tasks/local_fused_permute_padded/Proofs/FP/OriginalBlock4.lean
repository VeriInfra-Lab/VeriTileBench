import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalTraces0
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalTraces1
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalTraces2
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalTraces3

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 28000000
set_option linter.unusedSimpArgs false


def original_block4_code : List ComputeStmt := stageOriginal4.surfaceBody ++ stageOriginal5.surfaceBody ++ stageOriginal6.surfaceBody ++ stageOriginal7.surfaceBody ++ stageOriginal8.surfaceBody ++ stageOriginal9.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal4 runOriginal6 runOriginal7 runOriginal8 runOriginal9 in
theorem original_block4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s3 : State Word) (copied : OriginalCopies s3) (routed : OriginalFirstRoute s3) :
    ∃ t, Trace (model rest) b original_block4_code s3 t ∧ OriginalCopies t ∧ OriginalFirstRoute t := by
  obtain ⟨s4,t4,f4⟩ := traceOriginal4 rest b c s3
  obtain ⟨s5,t5,f5⟩ := executeLoopOriginal5 rest s4 b c.vto_copy_6 c.vsum_3
  obtain ⟨s6,t6,f6⟩ := traceOriginal6 rest b c s5
  obtain ⟨s7,t7,f7⟩ := traceOriginal7 rest b c s6
  obtain ⟨s8,t8,f8⟩ := traceOriginal8 rest b c s7
  obtain ⟨s9,t9,f9⟩ := traceOriginal9 rest b c s8
  refine ⟨s9,?_,?_,?_⟩
  · simpa only [original_block4_code,List.append_assoc] using t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9)))))
  · intro j
    rw [f9 "vto_copy_5" j.val (by decide), f8 "vto_copy_5" j.val (by decide), f7 "vto_copy_5" j.val (by decide), f6 "vto_copy_5" j.val (by decide), f5 "vto_copy_5" j.val (Or.inl (by decide)), f4 "vto_copy_5" j.val (by decide)]
    exact copied j
  · change (s9.mem "vscatter" 0).read .bool=Bool.true
    rw [f9 "vscatter" 0 (by decide), f8 "vscatter" 0 (by decide), f7 "vscatter" 0 (by decide), f6 "vscatter" 0 (by decide), f5 "vscatter" 0 (Or.inl (by decide)), f4 "vscatter" 0 (by decide)]
    exact routed

#axiomsClean original_block4

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
