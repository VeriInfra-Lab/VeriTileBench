import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyMask
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreTail

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldMlaKey_causal_scores (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (keyBounds) oldMlaForwardCausalScorePrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j)) ∧
      KeyInputFrame s t := by
  obtain ⟨masked,hMask,inMask,maskWords,maskFrame⟩ := oldMlaKey_causal_mask_ready rest s inputs
  obtain ⟨t,hScore,words,scoreFrame⟩ := oldMlaKey_causal_after_mask rest masked inMask maskWords
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold oldMlaForwardCausalScorePrefix
    rw [← List.append_assoc]
    exact hMask.concat hScore
  · exact words
  · exact maskFrame.trans scoreFrame

#axiomsClean oldMlaKey_causal_scores
end
end VeriTile.Triton.FP.BaddbmmMask
