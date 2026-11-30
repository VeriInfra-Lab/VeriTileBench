import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryOriginalSuffix
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryCandidateSuffix
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryOriginalBlock14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryOriginalBlock17
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryOriginalBlock20
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryCandidateBlock14
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryCandidateBlock17
import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.QueryCandidateBlock20
namespace VeriTile.Triton.FP.MLARotary.QueryGradient
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RopeLayout (model)
open VeriTile.Triton.FP.PermutePair (Word store16 minus16 plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

open VeriTile.Triton.FP.MLARotary.Prefix
  (selected execute_prefix originalWrites candidateWrites prefixOriginal prefixCandidate)

theorem query_results (oracle : Algebra Word) (b : RegionName→Nat) (fits : Caps b)
    (s : State Word) (input : s.mem "input0" 0=Cell.mk .bf16 (store16 minus16)) :
    ∃ x y,
      Trace (model (selected oracle)) b
        VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.Kernels.original.surfaceBody s x ∧
      Trace (model (selected oracle)) b
        VeriTile.Bench.PretrainKernels.local_mla_rope_fused_dq.Kernels.candidate.surfaceBody s y ∧
      x.mem "out" 0=Cell.mk .bf16 (store16 minus16) ∧
      y.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨o,c,start⟩ := execute_prefix oracle b s (prefix_bounds b fits)
  let rest := selected oracle
  obtain ⟨o14,old14,frame14⟩ := run_original_block14 rest b fits o
  obtain ⟨o17,old17,frame17⟩ := run_original_block17 rest b fits o14
  obtain ⟨o20,old20,frame20⟩ := run_original_block20 rest b fits o17
  have oldInput : o20.mem "input0" 0=Cell.mk .bf16 (store16 minus16) := by
    rw [frame20,frame17,frame14,start.originalFrame _ _ (by decide)]
    exact input
  obtain ⟨x,original,observedX⟩ := original_suffix oracle b fits o20 oldInput
  obtain ⟨c14,new14,keep14⟩ := run_candidate_block14 rest b fits c
  obtain ⟨c17,new17,keep17⟩ := run_candidate_block17 rest b fits c14
  obtain ⟨c20,new20,keep20⟩ := run_candidate_block20 rest b fits c17
  have newInput : c20.mem "input0" 0=Cell.mk .bf16 (store16 minus16) := by
    rw [keep20,keep17,keep14,start.candidateFrame _ _ (by decide)]
    exact input
  obtain ⟨y,candidate,observedY⟩ := candidate_suffix oracle b fits c20 newInput
  refine ⟨x,y,?_,?_,observedX,observedY⟩
  · rw [original_source]
    simpa only [originalBlock14,originalBlock17,originalBlock20,originalSuffix,List.append_assoc]
      using start.originalTrace.concat (old14.concat (old17.concat (old20.concat original)))
  · rw [candidate_source]
    simpa only [candidateBlock14,candidateBlock17,candidateBlock20,candidateSuffix,candidateSlices,candidateMerge,List.append_assoc]
      using start.candidateTrace.concat (new14.concat (new17.concat (new20.concat candidate)))

#axiomsClean query_results

end
end VeriTile.Triton.FP.MLARotary.QueryGradient
