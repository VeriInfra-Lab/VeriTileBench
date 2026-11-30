import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardSoftmaxCausalWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardRoundCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody newMlaForwardSoftmaxRun newMlaForwardRoundRun

def newMlaForwardCausalProbabilityPrefix : List ComputeStmt :=
  newMlaForwardCausalScorePrefix ++ (newMlaForwardSoftmax.surfaceBody ++ newMlaForwardRound.surfaceBody)

theorem newMlaForward_causal_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true) newMlaForwardCausalProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (Causal.prob Bool.true q j)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  let M := profile Bool.true rest
  let bounds := valueBounds Bool.true
  obtain ⟨scored,scoreTrace,scoreWords,scoreFrame⟩ := newMlaForward_causal_scores rest s inputs
  have softSafe : Safety.traceSafeList M bounds (newMlaForwardSoftmaxWidth 131072).surfaceBody scored :=
    newMlaForwardSoftmax_safe 131072 M scored bounds (by decide +kernel) (by decide +kernel)
  obtain ⟨soft,softTrace,softEq⟩ := captureTrace (newMlaForwardSoftmaxRun 131072 M scored) softSafe
  have probSafe : Safety.traceSafeList M bounds (newMlaForwardRoundWidth 131072).surfaceBody soft :=
    newMlaForwardRound_safe 131072 Bool.true rest soft bounds (by decide +kernel) (by decide +kernel)
  obtain ⟨prob,probTrace,probEq⟩ := captureTrace (newMlaForwardRoundRun 131072 Bool.true rest soft) probSafe
  refine ⟨prob,scoreTrace.concat (softTrace.concat probTrace),?_,?_⟩
  · intro g q j
    let off := g.val*16384+q.val*128+j.val
    have sEq := congrArg (fun z : State Carrier=>(z.mem "candidate_vsoftmax" off).read .real) softEq
    have softWord := sEq.trans (read_cell (d:=.real)
      (newMlaForwardSoftmax_causal_p rest scored g q j (scoreWords g q)))
    have pEq := congrArg (fun z : State Carrier=>(z.mem "candidate_vto_copy_1" off).read .bf16) probEq
    exact pEq.trans (read_cell (d:=.bf16) (newMlaForwardRound_causal_cell rest soft g q j softWord))
  · intro i
    have e1 := congrArg (fun z : State Carrier=>z.mem "input2" i) probEq
    have e2 := congrArg (fun z : State Carrier=>z.mem "input2" i) softEq
    dsimp only at e1 e2
    rw [e1,newMlaForwardRound_frame 131072 Bool.true rest soft "input2" i (Or.inl (by decide)),
      e2,newMlaForwardSoftmax_frame 131072 M scored "input2" i (Or.inl (by decide)),scoreFrame i]
    exact inputs.value i

#axiomsClean newMlaForward_causal_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
