import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.CandidateTraces3

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 negativeInput sample initialWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FusedPermutePair (model stored_bf16 stored_real SignedBF16)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 28000000
set_option linter.unusedSimpArgs false


def candidate_suffix_code : List ComputeStmt := stageCandidate20.surfaceBody ++ stageCandidate21.surfaceBody ++ stageCandidate22.surfaceBody

attribute [local irreducible] ComputeKernel.surfaceBody runCandidate20 runCandidate22 in
theorem candidate_suffix (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b)
    (s19 : State Word) (copied : NegativeCopies s19) :
    ∃ t, Trace (model rest) b candidate_suffix_code s19 t ∧
      t.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨s20,t20,_,masked⟩ := traceCandidate20 rest b c s19 copied
  obtain ⟨s21,t21,word21,_⟩ := scatter21Execution rest s20 b c.candidate_vwhere_5 c.candidate_vwhere_6 masked c.candidate_vscatter_add_2
  have read : (s21.mem "candidate_vscatter_add_2" 0).read .bf16=store16 plus16 :=
    stored_bf16 (s:=s21) (word21 ⟨0,by decide⟩)
  obtain ⟨s22,t22,_,word⟩ := traceCandidate22 rest b c s21 read
  refine ⟨s22,?_,word⟩
  simpa only [candidate_suffix_code,List.append_assoc] using t20.concat (t21.concat (t22))

#axiomsClean candidate_suffix

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
