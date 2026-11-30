import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CopyTrace
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Caps
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Observations
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Scatter
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopCandidate7
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopCandidate12
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.LoopCandidate15

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false


def NegativeCopies (s : State Word) : Prop :=
  ∀ i : Fin 524288, (s.mem "candidate_vto_copy_5" i.val).read .bf16=store16 minus16

def candidate_prefix_code : List ComputeStmt := stageCandidate0.surfaceBody ++ stageCandidate1.surfaceBody ++ stageCandidate2.surfaceBody ++ stageCandidate3.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate3 in
theorem candidate_prefix (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) :
    ∃ t, Trace (model rest) b candidate_prefix_code sample t ∧ NegativeCopies t := by
  obtain ⟨s0,t0,f0⟩ := VeriTile.Triton.FP.FusedPermutePair.executeRank0 rest sample b c.parameter0 c.candidate_vtopk_value
  obtain ⟨s1,t1,f1⟩ := VeriTile.Triton.FP.FusedPermutePair.executeRank1 rest s0 b c.parameter0 c.candidate_vtopk_index
  obtain ⟨s2,t2,f2⟩ := VeriTile.Triton.FP.FusedPermutePair.executeLoop2 rest s1 b c.candidate_vtopk_index c.candidate_vscatter
  have input : SourceZero s2 := by
    intro j
    rw [f2 "input0" j (Or.inl (by decide)), f1 "input0" j (Or.inl (by decide)), f0 "input0" j (Or.inl (by decide))]
    exact initialWord j
  obtain ⟨s3,traced,copied⟩ := trace_candidate_copy rest b 524288 s2 input c.input0 c.candidate_vto_copy_5
  have t3 : Trace (model rest) b stageCandidate3.surfaceBody s2 s3 := by
    rw [←widthCandidate3_exact]
    exact traced
  refine ⟨s3,?_,copied⟩
  unfold candidate_prefix_code
  exact ((t0.concat t1).concat t2).concat t3

#axiomsClean candidate_prefix

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
