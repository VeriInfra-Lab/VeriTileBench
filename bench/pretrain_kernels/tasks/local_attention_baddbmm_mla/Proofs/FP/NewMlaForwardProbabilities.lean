import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardSoftmaxWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardRoundRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody newMlaForwardSoftmaxRun newMlaForwardRoundRun

def newMlaForwardProbabilityPrefix : List ComputeStmt :=
  newMlaForwardScorePrefix ++ (newMlaForwardSoftmax.surfaceBody ++ newMlaForwardRound.surfaceBody)

theorem newMlaForward_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (forwardBounds Bool.true) newMlaForwardProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (j : Fin 128), (t.mem "candidate_vto_copy_1" (g.val*16384+j.val)).read .bf16 =
        value16 (probabilityAt Bool.true j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  let M := profile Bool.true rest
  let bounds := forwardBounds Bool.true
  obtain ⟨scored,scoreTrace,scoreWords,scoreFrame⟩ := newMlaForward_scores rest s inputs
  let soft := newMlaForwardSoftmaxRun 131072 M scored
  have softTrace : Trace M bounds newMlaForwardSoftmax.surfaceBody scored soft.val :=
    ⟨soft.property,newMlaForwardSoftmax_safe 131072 M scored bounds (by decide +kernel) (by decide +kernel)⟩
  let prob := newMlaForwardRoundRun 131072 Bool.true rest soft.val
  have probTrace : Trace M bounds newMlaForwardRound.surfaceBody soft.val prob.val :=
    ⟨prob.property,newMlaForwardRound_safe 131072 Bool.true rest soft.val bounds (by decide +kernel) (by decide +kernel)⟩
  refine ⟨prob.val,scoreTrace.concat (softTrace.concat probTrace),?_,?_⟩
  · intro g j
    have softWord := read_cell (d:=.real) (newMlaForwardSoftmax_p rest scored g j (scoreWords g))
    exact read_cell (d:=.bf16) (newMlaForwardRound_row rest soft.val g j softWord)
  · intro i
    rw [newMlaForwardRound_frame 131072 Bool.true rest soft.val "input2" i (Or.inl (by decide)),
      newMlaForwardSoftmax_frame 131072 M scored "input2" i (Or.inl (by decide)),scoreFrame i]
    exact inputs.value i

#axiomsClean newMlaForward_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
