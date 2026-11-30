import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

abbrev newForwardScorePrefix : List ComputeStmt :=
  newRegularCausalScorePrefix

theorem newForward_scores (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) newForwardScorePrefix s t ∧
      (∀ (g : Fin 32) (j : Fin 128), (t.mem "candidate_vmasked_fill" (g.val*16384+j.val)).read .real =
        value32 (scoreAt Bool.false Bool.true j.val)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  have cap : RegularScoreCapacity (forwardBounds Bool.false) := by constructor <;> decide +kernel
  obtain ⟨t, trace, words, frame⟩ :=
    newRegular_causal_scores (forwardBounds Bool.false) cap rest s ⟨inputs.query, inputs.key⟩
  refine ⟨t, trace, ?_, frame⟩
  intro g j
  by_cases first : j.val = 0 <;>
    simpa [Fin.val_zero,Nat.zero_mul,Nat.zero_add,Causal.score,Causal.masked,scoreAt,Nat.pos_iff_ne_zero,first]
      using words g 0 j

#axiomsClean newForward_scores

end
end VeriTile.Triton.FP.BaddbmmMask
