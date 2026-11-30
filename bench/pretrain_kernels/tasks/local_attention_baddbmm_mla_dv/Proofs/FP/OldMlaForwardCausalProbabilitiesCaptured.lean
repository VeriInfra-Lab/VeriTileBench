import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardSoftmaxCausalWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardRoundCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardSoftmaxRun oldMlaForwardRoundRun

def oldMlaForwardCausalProbabilityPrefix : List ComputeStmt :=
  oldMlaForwardCausalScorePrefix ++ (oldMlaForwardSoftmax.surfaceBody ++ oldMlaForwardRound.surfaceBody)

theorem oldMlaForward_causal_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true) oldMlaForwardCausalProbabilityPrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (Causal.prob Bool.false q j)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  let M := profile Bool.true rest
  let bounds := valueBounds Bool.true
  obtain ⟨scored,scoreTrace,scoreWords,scoreFrame⟩ := oldMlaForward_causal_scores rest s inputs
  have softSafe : Safety.traceSafeList M bounds (oldMlaForwardSoftmaxWidth 131072).surfaceBody scored :=
    oldMlaForwardSoftmax_safe 131072 M scored bounds (by decide +kernel) (by decide +kernel)
  obtain ⟨soft,softTrace,softEq⟩ := captureTrace (oldMlaForwardSoftmaxRun 131072 M scored) softSafe
  have probSafe : Safety.traceSafeList M bounds (oldMlaForwardRoundWidth 131072).surfaceBody soft :=
    oldMlaForwardRound_safe 131072 Bool.true rest soft bounds (by decide +kernel) (by decide +kernel)
  obtain ⟨prob,probTrace,probEq⟩ := captureTrace (oldMlaForwardRoundRun 131072 Bool.true rest soft) probSafe
  refine ⟨prob,scoreTrace.concat (softTrace.concat probTrace),?_,?_⟩
  · intro g q j
    let off := g.val*16384+q.val*128+j.val
    have sEq := congrArg (fun z : State Carrier=>(z.mem "vsoftmax" off).read .real) softEq
    have softWord := sEq.trans (read_cell (d:=.real)
      (oldMlaForwardSoftmax_causal_p rest scored g q j (scoreWords g q)))
    have pEq := congrArg (fun z : State Carrier=>(z.mem "vto_copy_1" off).read .bf16) probEq
    exact pEq.trans (read_cell (d:=.bf16) (oldMlaForwardRound_causal_cell rest soft g q j softWord))
  · intro i
    have e1 := congrArg (fun z : State Carrier=>z.mem "input2" i) probEq
    have e2 := congrArg (fun z : State Carrier=>z.mem "input2" i) softEq
    dsimp only at e1 e2
    rw [e1,oldMlaForwardRound_frame 131072 Bool.true rest soft "input2" i (Or.inl (by decide)),
      e2,oldMlaForwardSoftmax_frame 131072 M scored "input2" i (Or.inl (by decide)),scoreFrame i]
    exact inputs.value i

#axiomsClean oldMlaForward_causal_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
