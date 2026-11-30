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


def original_block12_code : List ComputeStmt := stageOriginal12.surfaceBody ++ stageOriginal13.surfaceBody ++ stageOriginal14.surfaceBody ++ stageOriginal15.surfaceBody ++ stageOriginal16.surfaceBody ++ stageOriginal17.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal12 runOriginal14 runOriginal15 runOriginal16 runOriginal17 in
theorem original_block12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s11 : State Word) (copied : OriginalCopies s11) (routed : OriginalFirstRoute s11)
    (zero11 : (s11.mem "vsub_4" 0).read .int=0) :
    ∃ t, Trace (model rest) b original_block12_code s11 t ∧ OriginalCopies t ∧
      (t.mem "veq" 0).read .bool=Bool.true := by
  have selected12 : (s11.mem "vscatter" 0).read .bool=Bool.true := routed
  obtain ⟨s12,t12,f12,word12⟩ := traceOriginal12 rest b c s11 selected12
  have one12 : (s12.mem "vto_copy_7" 0).read .int=1 := by rw [word12]; rfl
  obtain ⟨s13,t13,head13,f13⟩ := original_cumsum13_first rest s12 b c.vto_copy_7 c.vcumsum_3
  have one13 : (s13.mem "vcumsum_3" 0).read .int=1 := by rw [head13]; exact one12
  obtain ⟨s14,t14,f14,word14⟩ := traceOriginal14 rest b c s13 one13
  have zero14 : (s14.mem "vsub_5" 0).read .int=0 := by rw [word14]; rfl
  have priorZero : (s14.mem "vsub_4" 0).read .int=0 := by
    rw [f14 "vsub_4" 0 (by decide),f13 "vsub_4" 0 (by decide),f12 "vsub_4" 0 (by decide)]
    exact zero11
  obtain ⟨s15,t15,f15,word15⟩ := traceOriginal15 rest b c s14 zero14 priorZero
  have zero15 : (s15.mem "vadd_3" 0).read .int=0 := by rw [word15]; rfl
  have occupied : (s15.mem "vscatter" 0).read .bool=Bool.true := by
    rw [f15 "vscatter" 0 (by decide),f14 "vscatter" 0 (by decide),f13 "vscatter" 0 (by decide),f12 "vscatter" 0 (by decide)]
    exact selected12
  obtain ⟨s16,t16,f16,word16⟩ := traceOriginal16 rest b c s15 occupied zero15
  have zero16 : (s16.mem "vwhere_4" 0).read .int=0 := by rw [word16]; rfl
  obtain ⟨s17,t17,f17,word17⟩ := traceOriginal17 rest b c s16 zero16
  have zeroMatch : (s17.mem "veq" 0).read .bool=Bool.true := by rw [word17]; rfl
  refine ⟨s17,?_,?_,zeroMatch⟩
  · simpa only [original_block12_code,List.append_assoc] using t12.concat (t13.concat (t14.concat (t15.concat (t16.concat (t17)))))
  · intro j
    rw [f17 "vto_copy_5" j.val (by decide), f16 "vto_copy_5" j.val (by decide), f15 "vto_copy_5" j.val (by decide), f14 "vto_copy_5" j.val (by decide), f13 "vto_copy_5" j.val (by decide), f12 "vto_copy_5" j.val (by decide)]
    exact copied j

#axiomsClean original_block12

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
