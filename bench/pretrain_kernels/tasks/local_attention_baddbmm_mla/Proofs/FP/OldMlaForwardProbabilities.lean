import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardSoftmaxWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardRoundRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardSoftmaxRun oldMlaForwardRoundRun

def oldMlaForwardProbabilityPrefix : List ComputeStmt :=
  oldMlaForwardScorePrefix ++ (oldMlaForwardSoftmax.surfaceBody ++ oldMlaForwardRound.surfaceBody)

theorem oldMlaForward_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (forwardBounds Bool.true) oldMlaForwardProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+j.val)).read .bf16 =
        value16 (probabilityAt Bool.false j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  let M := profile Bool.true rest
  let bounds := forwardBounds Bool.true
  obtain ⟨scored,scoreTrace,scoreWords,scoreFrame⟩ := oldMlaForward_scores rest s inputs
  let soft := oldMlaForwardSoftmaxRun 131072 M scored
  have softTrace : Trace M bounds oldMlaForwardSoftmax.surfaceBody scored soft.val :=
    ⟨soft.property,oldMlaForwardSoftmax_safe 131072 M scored bounds (by decide +kernel) (by decide +kernel)⟩
  let prob := oldMlaForwardRoundRun 131072 Bool.true rest soft.val
  have probTrace : Trace M bounds oldMlaForwardRound.surfaceBody soft.val prob.val :=
    ⟨prob.property,oldMlaForwardRound_safe 131072 Bool.true rest soft.val bounds (by decide +kernel) (by decide +kernel)⟩
  refine ⟨prob.val,scoreTrace.concat (softTrace.concat probTrace),?_,?_⟩
  · intro g j
    have softWord := read_cell (d:=.real) (oldMlaForwardSoftmax_p rest scored g j (scoreWords g))
    exact read_cell (d:=.bf16) (oldMlaForwardRound_row rest soft.val g j softWord)
  · intro i
    rw [oldMlaForwardRound_frame 131072 Bool.true rest soft.val "input2" i (Or.inl (by decide)),
      oldMlaForwardSoftmax_frame 131072 M scored "input2" i (Or.inl (by decide)),scoreFrame i]
    exact inputs.value i

#axiomsClean oldMlaForward_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
