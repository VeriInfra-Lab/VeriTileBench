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


def original_block10_code : List ComputeStmt := stageOriginal10.surfaceBody ++ stageOriginal11.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal11 in
theorem original_block10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s9 : State Word) (copied : OriginalCopies s9) (routed : OriginalFirstRoute s9) :
    ∃ t, Trace (model rest) b original_block10_code s9 t ∧ OriginalCopies t ∧ OriginalFirstRoute t ∧ (t.mem "vsub_4" 0).read .int=0 := by
  obtain ⟨s10,t10,head10,f10⟩ := original_cumsum10_first rest s9 b c.vmul_1 c.vcumsum_2
  have first : (s10.mem "vmul_1" 0).read .int=(s9.mem "vmul_1" 0).read .int := by
    rw [f10 "vmul_1" 0 (by decide)]
  have both : (s10.mem "vcumsum_2" 0).read .int=(s9.mem "vmul_1" 0).read .int := by
    rw [head10]
    rfl
  obtain ⟨s11,t11,f11,word⟩ := traceOriginal11 rest b c s10 _ both first
  have zero11 : (s11.mem "vsub_4" 0).read .int=0 := by rw [word]; rfl
  refine ⟨s11,?_,?_,?_,zero11⟩
  · simpa only [original_block10_code,List.append_assoc] using t10.concat (t11)
  · intro j
    rw [f11 "vto_copy_5" j.val (by decide), f10 "vto_copy_5" j.val (by decide)]
    exact copied j
  · change (s11.mem "vscatter" 0).read .bool=Bool.true
    rw [f11 "vscatter" 0 (by decide), f10 "vscatter" 0 (by decide)]
    exact routed

#axiomsClean original_block10

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
