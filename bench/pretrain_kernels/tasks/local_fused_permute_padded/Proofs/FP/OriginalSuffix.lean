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


def original_suffix_code : List ComputeStmt := stageOriginal18.surfaceBody ++ stageOriginal19.surfaceBody ++ stageOriginal20.surfaceBody ++ stageOriginal21.surfaceBody ++ stageOriginal22.surfaceBody ++ stageOriginal23.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal18 runOriginal20 runOriginal21 runOriginal22 runOriginal23 in
theorem original_suffix (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s17 : State Word) (copied : OriginalCopies s17) (zeroMatch : (s17.mem "veq" 0).read .bool=Bool.true) :
    ∃ t, Trace (model rest) b original_suffix_code s17 t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  obtain ⟨s18,t18,f18⟩ := traceOriginal18 rest b c s17
  obtain ⟨s19,t19,f19⟩ := executeLoopOriginal19 rest s18 b c.vwhere_5 c.vsum_4
  have match19 : (s19.mem "veq" 0).read .bool=Bool.true := by
    rw [f19 "veq" 0 (Or.inl (by decide)),f18 "veq" 0 (by decide)]
    exact zeroMatch
  obtain ⟨s20,t20,f20,occupied20⟩ := traceOriginal20 rest b c s19 match19
  have kept : OriginalCopiesAt 524288 s20 := by
    intro j
    rw [f20 "vto_copy_5" j.val (by decide),f19 "vto_copy_5" j.val (Or.inl (by decide)),
        f18 "vto_copy_5" j.val (by decide)]
    exact copied j
  obtain ⟨s21,t21,f21,stored21⟩ := traceOriginal21 rest b c s20 kept
  have occupied21 : (s21.mem "vany_2" 0).read .bool=Bool.true := by
    rw [f21 "vany_2" 0 (by decide),occupied20]
    rfl
  obtain ⟨s22,t22,_,observed22⟩ := traceOriginal22 rest b c s21 occupied21 (stored_bf16 stored21)
  obtain ⟨s23,t23,_,observed23⟩ := traceOriginal23 rest b c s22 (stored_bf16 observed22)
  refine ⟨s23,?_,observed23⟩
  simpa only [original_suffix_code,List.append_assoc] using t18.concat (t19.concat (t20.concat (t21.concat (t22.concat (t23)))))

#axiomsClean original_suffix

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
