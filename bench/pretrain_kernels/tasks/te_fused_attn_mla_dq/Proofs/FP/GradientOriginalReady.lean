import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginalMiddle
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 16000000

def originalGradientPrefix : List ComputeStmt :=
  originalScorePrefix ++ original6.surfaceBody ++ originalGradientMiddle

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem original_gradient_prefix (rest : Algebra Carrier) (s : State Carrier) (inputs : GradientInputs s) :
    ∃ t, Trace (selected rest) gradientBounds originalGradientPrefix s t ∧
      (∀ j : Fin 16384, (t.mem "vmul_1" j.val).read .bf16=value16 nan16) ∧ GradientInputs t := by
  obtain ⟨s5,t5,scores,orig⟩ := gradient_original_scores rest s inputs
  obtain ⟨s6,t6,prob,f6⟩ := gradient_softmax_stage Bool.false rest original6 "vto_copy" "vsoftmax"
    131072 (by decide) original6_code (by decide +kernel) (by decide +kernel) s5 scores
  have preserved : GradientInputs s6 := by
    apply orig.frame
    intro r input i
    rcases input with h|h|h|h <;> subst r <;> exact f6 _ i (by decide)
  obtain ⟨t,trace,words,done⟩ := original_gradient_middle rest s6 prob preserved
  refine ⟨t,?_,words,done⟩
  unfold originalGradientPrefix
  exact (t5.concat t6).concat trace

#axiomsClean original_gradient_prefix
end
end VeriTile.Triton.FP.TEMlaPair.Forward
