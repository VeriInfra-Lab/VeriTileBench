import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardSoftmaxCausalWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value32)
noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 11500000
attribute [local irreducible] profile ComputeKernel.surfaceBody newMlaForwardSoftmaxRun

def newMlaKeyProbabilityPrefix : List ComputeStmt :=
  newMlaForwardCausalScorePrefix ++ newMlaForwardSoftmax.surfaceBody

theorem newMlaKey_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaKeyProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (KeyGradient.probability32 Bool.true q j)) ∧ KeyInputFrame s t := by
  let M := profile Bool.true rest
  obtain ⟨mid,head,words,frame⟩ := newMlaKey_causal_scores rest s inputs
  let soft := newMlaForwardSoftmaxRun 131072 M mid
  have tail : Trace M keyBounds newMlaForwardSoftmax.surfaceBody mid soft.val :=
    ⟨soft.property,newMlaForwardSoftmax_safe 131072 M mid keyBounds (by decide +kernel) (by decide +kernel)⟩
  refine ⟨soft.val,head.concat tail,?_,?_⟩
  · intro g q j
    exact read_cell (d:=.real) (newMlaForwardSoftmax_causal_p rest mid g q j (words g q))
  · intro r input i
    exact (newMlaForwardSoftmax_frame 131072 M mid r i
      (Or.inl (key_input_ne input (by decide)))).trans (frame r input i)

#axiomsClean newMlaKey_probabilities
end
end VeriTile.Triton.FP.BaddbmmMask
