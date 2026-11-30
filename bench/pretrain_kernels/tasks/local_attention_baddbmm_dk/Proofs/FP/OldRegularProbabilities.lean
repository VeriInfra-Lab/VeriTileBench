import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldRegularCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardSoftmaxCausalWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RunPostcondition
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.InputFrame

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

attribute [local irreducible] ComputeKernel.surfaceBody profile oldForwardSoftmaxRun

def oldRegularProbabilityPrefix : List ComputeStmt :=
  oldRegularCausalScorePrefix ++ oldForwardSoftmax.surfaceBody

theorem oldRegularProbabilityPrefix_inputs (r : RegionName) (inInput : KeyInputRegion r) :
    InputFrame.avoids r oldRegularProbabilityPrefix=Bool.true := by
  simp only [KeyInputRegion,List.mem_cons,List.not_mem_nil,or_false] at inInput
  rcases inInput with h|h|h|h <;> subst r <;> decide +kernel

private theorem runSoftmax (n : Nat) (widthFit : n ≤ 524288) (hasSum : Bool)
    (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (q k : Fin 128),
      (s.mem "vto_copy" (g.val * 16384 + q.val * 128 + k.val)).read .real =
        value32 (Causal.score Bool.false Bool.false q k)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum)
        (oldForwardSoftmaxWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q k : Fin 128), g.val * 16384 + q.val * 128 + k.val < n →
        (t.mem "vsoftmax" (g.val * 16384 + q.val * 128 + k.val)).read .real =
          value32 (KeyGradient.probability32 Bool.false q k)) := by
  let next := oldForwardSoftmaxRun n (profile Bool.false rest) s
  have cap := gradient_score_capacity hasSum
  have safe := oldForwardSoftmax_safe n (profile Bool.false rest) s (regularDerivativeBounds hasSum)
    cap.widen (widthFit.trans cap.softmax)
  exact ⟨next.val, ⟨next.property,safe⟩,
    fun g q k inside => read_cell (oldForwardSoftmax_causal_p_at n rest s g q k inside (scores g q))⟩

theorem oldRegular_probabilities (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier) (inputs : RegularScoreInputs s) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) oldRegularProbabilityPrefix s t ∧
      (∀ (g : Fin 32) (q k : Fin 128), (t.mem "vsoftmax" (g.val*16384+q.val*128+k.val)).read .real =
        value32 (KeyGradient.probability32 Bool.false q k)) ∧ KeyInputFrame s t := by
  obtain ⟨m,head,scored,_⟩ := oldRegular_causal_scores (regularDerivativeBounds hasSum) (gradient_score_capacity hasSum) rest s inputs
  obtain ⟨t,last,result⟩ := runSoftmax 524288 (Nat.le_refl _) hasSum rest m scored
  have total : Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) oldRegularProbabilityPrefix s t := head.concat last
  refine ⟨t,total,(fun g q k => result g q k (oldForwardSoftmax_causal_fits g q k)),?_⟩
  intro r h i
  exact InputFrame.run_other (profile Bool.false rest) r i _ (oldRegularProbabilityPrefix_inputs r h) s t total.ran

#axiomsClean oldRegularProbabilityPrefix_inputs
#axiomsClean oldRegular_probabilities
end
end VeriTile.Triton.FP.BaddbmmMask
