import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidateMiddle
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 16000000

def candidateGradientPrefix : List ComputeStmt :=
  candidateScorePrefix ++ candidate6.surfaceBody ++ candidateGradientMiddle

attribute [local irreducible] selected ComputeKernel.surfaceBody in
theorem candidate_gradient_prefix (rest : Algebra Carrier) (s : State Carrier) (inputs : GradientInputs s) :
    ∃ t, Trace (selected rest) gradientBounds candidateGradientPrefix s t ∧
      (∀ j : Fin 16384, (t.mem "candidate_vmul_1" j.val).read .real=value32 zero32) ∧ GradientInputs t ∧ GradientWidened t := by
  obtain ⟨s5,t5,scores,orig,scalars⟩ := gradient_candidate_scores rest s inputs
  obtain ⟨s6,t6,prob,f6⟩ := gradient_softmax_stage Bool.true rest candidate6 "candidate_vmasked_fill" "candidate_vsoftmax"
    131072 (by decide) candidate6_code (by decide +kernel) (by decide +kernel) s5 scores
  have preserved : GradientInputs s6 := by
    apply orig.frame
    intro r input i
    rcases input with h|h|h|h <;> subst r <;> exact f6 _ i (by decide)
  have wide : GradientWidened s6 := by
    apply scalars.frame
    intro r input i
    rcases input with h|h <;> subst r <;> exact f6 _ i (by decide)
  obtain ⟨t,trace,words,done⟩ := candidate_gradient_middle rest s6 prob preserved wide
  refine ⟨t,?_,words,done⟩
  unfold candidateGradientPrefix
  exact (t5.concat t6).concat trace

#axiomsClean candidate_gradient_prefix
end
end VeriTile.Triton.FP.TEMlaPair.Forward
