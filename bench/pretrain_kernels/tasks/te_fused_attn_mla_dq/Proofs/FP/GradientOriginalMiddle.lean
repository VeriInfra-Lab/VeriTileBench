import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientGradientDenseStages
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientReductionStage
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientUpstream
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientScaling
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginalScores
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def originalGradientMiddle : List ComputeStmt :=
  gradientOriginal7.surfaceBody ++ gradientOriginal8.surfaceBody ++ gradientOriginal9.surfaceBody ++
    gradientOriginal10.surfaceBody ++ gradientOriginal11.surfaceBody

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem original_gradient_middle (rest : Algebra Carrier) (s : State Carrier)
    (prob : ∀ j : Fin 16384, (s.mem "vsoftmax" j.val).read .real=
      value32 (blockProbability Bool.false (j.val/128) (j.val%128)))
    (inputs : GradientInputs s) :
    ∃ t, Trace (selected rest) gradientBounds originalGradientMiddle s t ∧
      (∀ j : Fin 16384, (t.mem "vmul_1" j.val).read .bf16=value16 nan16) ∧
      GradientInputs t := by
  obtain ⟨s7,t7,f7,mats⟩ := gradientOriginal7_execution rest s gradientBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s8,t8,copy,f8⟩ := gradientOriginal8_stage rest s7 131072 (by decide +kernel) gradientOriginal8_width.symm
  have dotted (j : Fin 16384) : (s7.mem "vbmm_2" j.val).read .bf16=value16 zero16 := by
    have fact := (mats 0 (by decide) (blockRow j,blockKey j,PUnit.unit)).trans
      (gradient_original_matrix rest s (blockRow j) (blockKey j) inputs)
    rw [gradient_dot_block_address] at fact
    exact readCell fact
  have stored (j : Fin 16384) : (s8.mem "vto_copy_2" j.val).read .real=value32 zero32 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (copy ix).trans ?_
    simp only [ix,block_copy_address j,dotted,cast_widen,widen_zero]
  have p (j : Fin 16384) : (s8.mem "vsoftmax" j.val).read .real=
      value32 (blockProbability Bool.false (j.val/128) (j.val%128)) := by
    rw [f8 _ _ (by decide),f7 _ _ (Or.inl (by decide))]
    exact prob j
  obtain ⟨s9,t9,dscore,f9⟩ := gradient_reduction_stage Bool.false rest gradientOriginal9
    "vsoftmax" "vto_copy_2" "vsoftmax_backward_data" 131072 (by decide) original_gradient_code
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s8 p stored
  obtain ⟨s10,t10,masked,f10⟩ := gradientOriginal10_stage rest s9 131072 (by decide +kernel) gradientOriginal10_width.symm
  obtain ⟨s11,t11,scaled,f11⟩ := gradientOriginal11_stage rest s10 131072 (by decide +kernel) gradientOriginal11_width.symm
  have adjusted (j : Fin 16384) : (s10.mem "vto_copy_3" j.val).read .bf16=value16 nan16 := by
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (masked ix).trans ?_
    simp only [ix,block_copy_address j,dscore,scoreGradient,Bool.false_eq_true,if_false,cast_narrow,narrow_nan]
  refine ⟨s11,?_,?_,?_⟩
  · unfold originalGradientMiddle
    exact (((t7.concat t8).concat t9).concat t10).concat t11
  · intro j
    let ix : Fin 131072 := ⟨j.val,j.isLt.trans (by decide)⟩
    apply readCell
    refine (scaled ix).trans ?_
    simp only [ix,block_copy_address j,adjusted,nan_gradient_scaled]
  · have same : GradientInputs s11 := by
      apply inputs.frame
      intro r same i
      rcases same with h|h|h|h <;> subst r <;>
        rw [f11 _ _ (by decide),f10 _ _ (by decide),f9 _ _ (by decide),f8 _ _ (by decide),f7 _ _ (Or.inl (by decide))]
    exact same

#axiomsClean original_gradient_middle
end
end VeriTile.Triton.FP.TEMlaPair.Forward
