import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Caps
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Observations
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.OriginalRoute
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.RankValuesTail
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CumsumHeads
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopOriginal5
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopOriginal19

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false


def OriginalCopies (s : State Word) : Prop := ∀ i : Fin 524288, (s.mem "vto_copy_5" i.val).read .bf16=store16 minus16
def OriginalFirstRoute (s : State Word) : Prop := (s.mem "vscatter" 0).read .bool=Bool.true

def original_prefix_code : List ComputeStmt := stageOriginal0.surfaceBody ++ stageOriginal1.surfaceBody ++ stageOriginal2.surfaceBody ++ stageOriginal3.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runOriginal3 in
theorem original_prefix (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b original_prefix_code sample t ∧ OriginalCopies t ∧ OriginalFirstRoute t := by
  obtain ⟨s0,t0,f0⟩ := executeRank0 rest sample b c.parameter0 c.vtopk_value
  have scores : ZeroScores s0 := by
    intro i
    rw [f0 "parameter0" i (Or.inl (by decide))]
    rfl
  obtain ⟨s1,t1,indices,f1⟩ := original_top_one rest s0 b scores c.parameter0 c.vtopk_index
  obtain ⟨s2,t2,selections,f2⟩ := original_scatter_first rest s1 b indices c.vtopk_index c.vscatter
  have input : SourceZero s2 := by
    intro j
    rw [f2 "input0" j (by decide), f1 "input0" j (by decide), f0 "input0" j (Or.inl (by decide))]
    exact initialWord j
  obtain ⟨s3,traced,copied,f3⟩ := trace_original_copy rest b 524288 s2 input c.input0 c.vto_copy_5
  have t3 : Trace (model rest) b stageOriginal3.surfaceBody s2 s3 := by
    rw [←widthOriginal3_exact]
    exact traced
  refine ⟨s3,?_,copied,?_⟩
  · unfold original_prefix_code
    exact ((t0.concat t1).concat t2).concat t3
  · change (s3.mem "vscatter" 0).read .bool=Bool.true
    rw [f3 "vscatter" 0 (by decide),selections]
    rfl

#axiomsClean original_prefix

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
