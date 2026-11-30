import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryScoreGradDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQuerySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradScaleWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000

attribute [local irreducible] profile ComputeKernel.surfaceBody
  oldMlaKeyScoreGradWidenRun oldMlaKeySoftmaxGradientRun oldMlaKeyScoreGradRoundRun oldMlaKeyScoreGradScaleRun

def oldMlaQueryGradientPrefix : List ComputeStmt :=
  oldMlaKeyProbabilityPrefix ++ (oldMlaKeyScoreGradDot.surfaceBody ++ (oldMlaKeyScoreGradWiden.surfaceBody ++ (oldMlaKeySoftmaxGradient.surfaceBody ++ (oldMlaKeyScoreGradRound.surfaceBody ++ (oldMlaKeyScoreGradScale.surfaceBody)))))

theorem oldMlaQuery_published_dp (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (queryUpstream i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyProbabilityPrefix ++ (oldMlaKeyScoreGradDot.surfaceBody ++ oldMlaKeyScoreGradWiden.surfaceBody)) s t ∧
      (∀ (q j : Fin 128), (t.mem "vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.false q j)) ∧
      (∀ (q j : Fin 128), (t.mem "vto_copy_2" (q.val*128+j.val)).read .real=value32 (QueryGradient.upstreamWord q j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  obtain ⟨soft,pTrace,pWords,pFrame⟩ := oldMlaKey_probabilities rest s inputs
  obtain ⟨dot,dTrace,dFrame,dCells⟩ := oldMlaKeyScoreGradDot_execution Bool.true rest soft keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gWord (i : Nat) : (soft.mem "input3" i).read .bf16=value16 (queryUpstream i) := by
    rw [pFrame "input3" (by decide) i]
    exact upstream i
  have vWord (i : Nat) : (soft.mem "input2" i).read .bf16=value16 (valueInput i) := by
    rw [pFrame "input2" (by decide) i]
    exact inputs.value i
  have firstGrad (q j : Fin 128) :
      (dot.mem "vbmm_2" (q.val*128+j.val)).read .bf16=value16 (QueryGradient.upstreamBF q j) := by
    have w := (dCells 0 (by decide) (q,j,PUnit.unit)).trans
      (oldMlaQueryScoreGradDot_word rest soft q j gWord vWord)
    simpa only [dotOffset,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) w
  let wide := oldMlaKeyScoreGradWidenRun 131072 Bool.true rest dot
  have wTrace : Trace M keyBounds oldMlaKeyScoreGradWiden.surfaceBody dot wide.val :=
    ⟨wide.property,oldMlaKeyScoreGradWiden_safe 131072 Bool.true rest dot keyBounds
      (by decide +kernel) (by decide +kernel)⟩
  have dp (q j : Fin 128) :
      (wide.val.mem "vto_copy_2" (q.val*128+j.val)).read .real=value32 (QueryGradient.upstreamWord q j) := by
    exact (read_cell (d:=.real) (oldMlaKeyScoreGradWiden_word rest dot q j _ (firstGrad q j))).trans
      (congrArg value32 (QueryGradient.widen_seed q j))
  have probs (q j : Fin 128) :
      (wide.val.mem "vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.false q j) := by
    rw [oldMlaKeyScoreGradWiden_frame 131072 Bool.true rest dot "vsoftmax" _ (Or.inl (by decide)),
      dFrame "vsoftmax" _ (Or.inl (by decide))]
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWords 0 q j
  refine ⟨wide.val,pTrace.concat (dTrace.concat wTrace),probs,dp,?_⟩
  intro i
  rw [oldMlaKeyScoreGradWiden_frame 131072 Bool.true rest dot "input1" i (Or.inl (by decide)),
    dFrame "input1" i (Or.inl (by decide))]
  exact pFrame "input1" (by decide) i

theorem oldMlaQuery_backward_softmax (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ j : Fin 128, (s.mem "vsoftmax" (5*128+j.val)).read .real =
      value32 (KeyGradient.probability32 Bool.false 5 j))
    (dp : ∀ j : Fin 128, (s.mem "vto_copy_2" (5*128+j.val)).read .real =
      value32 (QueryGradient.upstreamWord 5 j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaKeySoftmaxGradient.surfaceBody s t ∧
      (∀ j : Fin 128, (t.mem "vsoftmax_backward_data" (5*128+j.val)).read .real = value32 (QueryGradient.scoreGradWord Bool.false 5 j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  have safe : Safety.traceSafeList M keyBounds (oldMlaKeySoftmaxGradientWidth 131072).surfaceBody s :=
    oldMlaKeySoftmaxGradient_safe 131072 M s keyBounds
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,trace,e⟩ := captureTrace (oldMlaKeySoftmaxGradientRun 131072 M s) safe
  refine ⟨out,trace,?_,?_⟩
  · intro j
    have reads := congrArg (fun t : State Carrier => (t.mem "vsoftmax_backward_data" (5*128+j.val)).read .real) e
    exact reads.trans (read_cell (d:=.real) (oldMlaQuerySoftmaxGradient_row_word rest s 5 j probs dp))
  · intro i
    exact (congrArg (fun t : State Carrier => t.mem "input1" i) e).trans
      (oldMlaKeySoftmaxGradient_frame 131072 M s "input1" i (Or.inl (by decide)))

theorem oldMlaQuery_finalize_gradients (rest : Algebra Carrier) (s : State Carrier)
    (dScore : ∀ j : Fin 128, (s.mem "vsoftmax_backward_data" (5*128+j.val)).read .real = value32 (QueryGradient.scoreGradWord Bool.false 5 j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyScoreGradRound.surfaceBody ++ oldMlaKeyScoreGradScale.surfaceBody) s t ∧
      (∀ j : Fin 128, (t.mem "vmul_1" (5*128+j.val)).read .bf16 = value16 (QueryGradient.oldScaledRow j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  have hSafe : Safety.traceSafeList M keyBounds (oldMlaKeyScoreGradRoundWidth 131072).surfaceBody s :=
    oldMlaKeyScoreGradRound_safe 131072 Bool.true rest s keyBounds (by decide +kernel) (by decide +kernel)
  obtain ⟨middle,head,hEq⟩ := captureTrace (oldMlaKeyScoreGradRoundRun 131072 Bool.true rest s) hSafe
  have tSafe : Safety.traceSafeList M keyBounds (oldMlaKeyScoreGradScaleWidth 131072).surfaceBody middle :=
    oldMlaKeyScoreGradScale_safe 131072 Bool.true rest middle keyBounds
      (by decide +kernel) (by decide +kernel)
  obtain ⟨out,tail,tEq⟩ := captureTrace (oldMlaKeyScoreGradScaleRun 131072 Bool.true rest middle) tSafe
  refine ⟨out,head.concat tail,?_,?_⟩
  · intro j
    have readMiddle := congrArg (fun t : State Carrier => (t.mem "vto_copy_3" (5*128+j.val)).read .bf16) hEq
    have middleWord := readMiddle.trans (read_cell (d:=.bf16)
      (oldMlaKeyScoreGradRound_word rest s 5 j _ (dScore j)))
    have readOut := congrArg (fun t : State Carrier => (t.mem "vmul_1" (5*128+j.val)).read .bf16) tEq
    exact readOut.trans (read_cell (d:=.bf16) (oldMlaKeyScoreGradScale_word rest middle 5 j _ middleWord))
  · intro i
    have hFrame := congrArg (fun t : State Carrier => t.mem "input1" i) hEq
    have tFrame := congrArg (fun t : State Carrier => t.mem "input1" i) tEq
    exact tFrame.trans ((oldMlaKeyScoreGradScale_frame 131072 Bool.true rest middle "input1" i
      (Or.inl (by decide))).trans (hFrame.trans (oldMlaKeyScoreGradRound_frame 131072 Bool.true rest s "input1" i
      (Or.inl (by decide)))))

theorem oldMlaQuery_gradients (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (queryUpstream i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaQueryGradientPrefix s t ∧
      (∀ j : Fin 128, (t.mem "vmul_1" (5*128+j.val)).read .bf16 = value16 (QueryGradient.oldScaledRow j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  obtain ⟨dot,head,probs,dp,left⟩ := oldMlaQuery_published_dp rest s inputs upstream
  obtain ⟨soft,mid,words,center⟩ := oldMlaQuery_backward_softmax rest dot (probs 5) (dp 5)
  obtain ⟨out,tail,grad,right⟩ := oldMlaQuery_finalize_gradients rest soft words
  refine ⟨out,?_,grad,fun i=>(right i).trans ((center i).trans (left i))⟩
  simpa only [oldMlaQueryGradientPrefix,List.append_assoc] using head.concat (mid.concat tail)

#axiomsClean oldMlaQuery_published_dp
#axiomsClean oldMlaQuery_backward_softmax
#axiomsClean oldMlaQuery_finalize_gradients
#axiomsClean oldMlaQuery_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
