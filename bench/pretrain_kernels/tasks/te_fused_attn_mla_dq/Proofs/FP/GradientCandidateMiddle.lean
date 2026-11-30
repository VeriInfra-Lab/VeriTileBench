import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientGradientDenseStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientReductionStage
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientUpstream
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientScaling
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidateScores
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def candidateGradientMiddle : List ComputeStmt :=
  gradientCandidate7.surfaceBody ++ gradientCandidate8.surfaceBody ++ gradientCandidate9.surfaceBody ++
    gradientCandidate10.surfaceBody ++ gradientCandidate11.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem candidate_gradient_middle (rest : Algebra Carrier) (s : State Carrier)
    (prob : ∀ j : Fin 16384, (s.mem "candidate_vsoftmax" j.val).read .real=
      value32 (blockProbability Bool.true (j.val/128) (j.val%128)))
    (inputs : GradientInputs s) (widened : GradientWidened s) :
    ∃ t, Trace (selected rest) gradientBounds candidateGradientMiddle s t ∧
      (∀ j : Fin 16384, (t.mem "candidate_vmul_1" j.val).read .real=value32 zero32) ∧
      GradientInputs t ∧ GradientWidened t := by
  obtain ⟨s7,t7,f7,mats⟩ := gradientCandidate7_execution rest s gradientBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s8,t8,copy,f8⟩ := gradientCandidate8_stage rest s7 131072 (by decide +kernel) gradientCandidate8_width.symm
  have dotted (j : Fin 16384) : (s7.mem "candidate_vbmm_2" j.val).read .bf16=value16 zero16 := by
    have fact := (mats 0 (by decide) (blockRow j,blockKey j,PUnit.unit)).trans
      (gradient_candidate_matrix rest s (blockRow j) (blockKey j) inputs)
    rw [gradient_dot_block_address] at fact
    exact readCell fact
  have stored (j : Fin 16384) : (s8.mem "candidate_vto_copy_3" j.val).read .real=value32 zero32 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (copy ix).trans ?_
    simp only [ix,block_copy_address j,dotted,cast_widen,widen_zero]
  have p (j : Fin 16384) : (s8.mem "candidate_vsoftmax" j.val).read .real=
      value32 (blockProbability Bool.true (j.val/128) (j.val%128)) := by
    rw [f8 _ _ (by decide),f7 _ _ (Or.inl (by decide))]
    exact prob j
  obtain ⟨s9,t9,dscore,f9⟩ := gradient_reduction_stage Bool.true rest gradientCandidate9
    "candidate_vsoftmax" "candidate_vto_copy_3" "candidate_vsoftmax_backward_data" 131072 (by decide) candidate_gradient_code
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s8 p stored
  obtain ⟨s10,t10,masked,f10⟩ := gradientCandidate10_stage rest s9 131072 (by decide +kernel) gradientCandidate10_width.symm
  obtain ⟨s11,t11,scaled,f11⟩ := gradientCandidate11_stage rest s10 131072 (by decide +kernel) gradientCandidate11_width.symm
  have adjusted (j : Fin 16384) : (s10.mem "candidate_vmasked_fill_1" j.val).read .real=value32 zero32 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (masked ix).trans ?_
    simp only [ix,block_copy_address j,block_triangle_address j,dscore,scoreGradient,if_true]
    exact congrArg (Cell.mk .real) (zero_gradient_masked rest ((s9.mem "candidate_vgt" j.val).read .bool))
  refine ⟨s11,?_,?_,?_⟩
  · unfold candidateGradientMiddle
    exact (((t7.concat t8).concat t9).concat t10).concat t11
  · intro j
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (scaled ix).trans ?_
    simp only [ix,block_copy_address j,adjusted,zero_gradient_scaled]
  · have same : GradientInputs s11 := by
      apply inputs.frame
      intro r same i
      rcases same with h|h|h|h <;> subst r <;>
        rw [f11 _ _ (by decide),f10 _ _ (by decide),f9 _ _ (by decide),f8 _ _ (by decide),f7 _ _ (Or.inl (by decide))]
    refine ⟨same,?_⟩
    apply widened.frame
    intro r same i
    rcases same with h|h <;> subst r <;>
      rw [f11 _ _ (by decide),f10 _ _ (by decide),f9 _ _ (by decide),f8 _ _ (by decide),f7 _ _ (Or.inl (by decide))]

#axiomsClean candidate_gradient_middle
end
end VeriTile.Triton.FP.TEMlaPair.Forward
