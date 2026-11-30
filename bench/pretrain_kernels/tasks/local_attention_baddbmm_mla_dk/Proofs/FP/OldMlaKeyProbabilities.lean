import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardSoftmaxCausalWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value32)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 11500000
attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardSoftmaxRun

def oldMlaKeyProbabilityPrefix : List ComputeStmt :=
  oldMlaForwardCausalScorePrefix ++ oldMlaForwardSoftmax.surfaceBody

theorem oldMlaKey_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaKeyProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vsoftmax" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (KeyGradient.probability32 Bool.false q j)) ∧ KeyInputFrame s t := by
  let M := profile Bool.true rest
  obtain ⟨mid,head,words,frame⟩ := oldMlaKey_causal_scores rest s inputs
  let soft := oldMlaForwardSoftmaxRun 131072 M mid
  have tail : Trace M keyBounds oldMlaForwardSoftmax.surfaceBody mid soft.val :=
    ⟨soft.property,oldMlaForwardSoftmax_safe 131072 M mid keyBounds (by decide +kernel) (by decide +kernel)⟩
  refine ⟨soft.val,head.concat tail,?_,?_⟩
  · intro g q j
    exact read_cell (d:=.real) (oldMlaForwardSoftmax_causal_p rest mid g q j (words g q))
  · intro r input i
    exact (oldMlaForwardSoftmax_frame 131072 M mid r i
      (Or.inl (key_input_ne input (by decide)))).trans (frame r input i)

#axiomsClean oldMlaKey_probabilities
end
end VeriTile.Triton.FP.BaddbmmMask
