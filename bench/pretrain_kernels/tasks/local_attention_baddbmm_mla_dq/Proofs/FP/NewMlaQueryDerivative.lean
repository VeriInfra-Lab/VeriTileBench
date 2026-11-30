import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryScoreGradDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQuerySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyMaskGradientWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000

attribute [local irreducible] profile ComputeKernel.surfaceBody
  newMlaKeyScoreGradWidenRun newMlaKeySoftmaxGradientRun newMlaKeyScoreGradRoundRun newMlaKeyMaskGradientRun

def newMlaQueryGradientPrefix : List ComputeStmt :=
  newMlaKeyProbabilityPrefix ++ (newMlaKeyScoreGradDot.surfaceBody ++ (newMlaKeyScoreGradWiden.surfaceBody ++ (newMlaKeySoftmaxGradient.surfaceBody ++ (newMlaKeyMaskGradient.surfaceBody ++ (newMlaKeyScoreGradRound.surfaceBody)))))

theorem newMlaQuery_published_dp (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (queryUpstream i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyProbabilityPrefix ++ (newMlaKeyScoreGradDot.surfaceBody ++ newMlaKeyScoreGradWiden.surfaceBody)) s t ∧
      (∀ (q j : Fin 128), (t.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.true q j)) ∧
      (∀ (q j : Fin 128), (t.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real=value32 (QueryGradient.upstreamWord q j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  obtain ⟨soft,pTrace,pWords,pFrame⟩ := newMlaKey_probabilities rest s inputs
  obtain ⟨dot,dTrace,dFrame,dCells⟩ := newMlaKeyScoreGradDot_execution Bool.true rest soft keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gWord (i : Nat) : (soft.mem "input3" i).read .bf16=value16 (queryUpstream i) := by
    rw [pFrame "input3" (by decide) i]
    exact upstream i
  have vWord (i : Nat) : (soft.mem "input2" i).read .bf16=value16 (valueInput i) := by
    rw [pFrame "input2" (by decide) i]
    exact inputs.value i
  have firstGrad (q j : Fin 128) :
      (dot.mem "candidate_vbmm_1" (q.val*128+j.val)).read .bf16=value16 (QueryGradient.upstreamBF q j) := by
    have w := (dCells 0 (by decide) (q,j,PUnit.unit)).trans
      (newMlaQueryScoreGradDot_word rest soft q j gWord vWord)
    simpa only [dotOffset,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) w
  let wide := newMlaKeyScoreGradWidenRun 131072 Bool.true rest dot
  have wTrace : Trace M keyBounds newMlaKeyScoreGradWiden.surfaceBody dot wide.val :=
    ⟨wide.property,newMlaKeyScoreGradWiden_safe 131072 Bool.true rest dot keyBounds
      (by decide +kernel) (by decide +kernel)⟩
  have dp (q j : Fin 128) :
      (wide.val.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real=value32 (QueryGradient.upstreamWord q j) := by
    exact (read_cell (d:=.real) (newMlaKeyScoreGradWiden_word rest dot q j _ (firstGrad q j))).trans
      (congrArg value32 (QueryGradient.widen_seed q j))
  have probs (q j : Fin 128) :
      (wide.val.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.true q j) := by
    rw [newMlaKeyScoreGradWiden_frame 131072 Bool.true rest dot "candidate_vsoftmax" _ (Or.inl (by decide)),
      dFrame "candidate_vsoftmax" _ (Or.inl (by decide))]
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWords 0 q j
  refine ⟨wide.val,pTrace.concat (dTrace.concat wTrace),probs,dp,?_⟩
  intro i
  rw [newMlaKeyScoreGradWiden_frame 131072 Bool.true rest dot "input1" i (Or.inl (by decide)),
    dFrame "input1" i (Or.inl (by decide))]
  exact pFrame "input1" (by decide) i

theorem newMlaQuery_backward_softmax (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ j : Fin 128, (s.mem "candidate_vsoftmax" (5*128+j.val)).read .real =
      value32 (KeyGradient.probability32 Bool.true 5 j))
    (dp : ∀ j : Fin 128, (s.mem "candidate_vto_copy_2" (5*128+j.val)).read .real =
      value32 (QueryGradient.upstreamWord 5 j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaKeySoftmaxGradient.surfaceBody s t ∧
      (∀ j : Fin 128, (t.mem "candidate_vsoftmax_backward_data" (5*128+j.val)).read .real = value32 (QueryGradient.scoreGradWord Bool.true 5 j)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  have safe : Safety.traceSafeList M keyBounds (newMlaKeySoftmaxGradientWidth 131072).surfaceBody s :=
    newMlaKeySoftmaxGradient_safe 131072 M s keyBounds
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨out,trace,e⟩ := captureTrace (newMlaKeySoftmaxGradientRun 131072 M s) safe
  refine ⟨out,trace,?_,?_⟩
  · intro j
    have reads := congrArg (fun t : State Carrier => (t.mem "candidate_vsoftmax_backward_data" (5*128+j.val)).read .real) e
    exact reads.trans (read_cell (d:=.real) (newMlaQuerySoftmaxGradient_row_word rest s 5 j probs dp))
  · intro i
    exact (congrArg (fun t : State Carrier => t.mem "input1" i) e).trans
      (newMlaKeySoftmaxGradient_frame 131072 M s "input1" i (Or.inl (by decide)))

theorem newMlaQuery_finalize_gradients (rest : Algebra Carrier) (s : State Carrier)
    (dScore : ∀ j : Fin 128, (s.mem "candidate_vsoftmax_backward_data" (5*128+j.val)).read .real = value32 (QueryGradient.scoreGradWord Bool.true 5 j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyMaskGradient.surfaceBody ++ newMlaKeyScoreGradRound.surfaceBody) s t ∧
      (∀ j : Fin 128, (t.mem "candidate_vto_copy_3" (5*128+j.val)).read .bf16 = value16 (zero16)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  let M := profile Bool.true rest
  have hSafe : Safety.traceSafeList M keyBounds (newMlaKeyMaskGradientWidth 131072).surfaceBody s :=
    newMlaKeyMaskGradient_safe 131072 Bool.true rest s keyBounds (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  obtain ⟨middle,head,hEq⟩ := captureTrace (newMlaKeyMaskGradientRun 131072 Bool.true rest s) hSafe
  have tSafe : Safety.traceSafeList M keyBounds (newMlaKeyScoreGradRoundWidth 131072).surfaceBody middle :=
    newMlaKeyScoreGradRound_safe 131072 Bool.true rest middle keyBounds
      (by decide +kernel) (by decide +kernel)
  obtain ⟨out,tail,tEq⟩ := captureTrace (newMlaKeyScoreGradRoundRun 131072 Bool.true rest middle) tSafe
  refine ⟨out,head.concat tail,?_,?_⟩
  · intro j
    have readMiddle := congrArg (fun t : State Carrier => (t.mem "candidate_vmasked_fill_1" (5*128+j.val)).read .real) hEq
    have zero := (dScore j).trans (congrArg value32 (QueryGradient.candidate_gradient_zero j))
    have middleWord := readMiddle.trans (read_cell (d:=.real) (newMlaKeyMaskGradient_word rest s 5 j zero))
    have readOut := congrArg (fun t : State Carrier => (t.mem "candidate_vto_copy_3" (5*128+j.val)).read .bf16) tEq
    have zero16Word : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
    exact readOut.trans ((read_cell (d:=.bf16) (newMlaKeyScoreGradRound_word rest middle 5 j _ middleWord)).trans
      (congrArg value16 zero16Word))
  · intro i
    have hFrame := congrArg (fun t : State Carrier => t.mem "input1" i) hEq
    have tFrame := congrArg (fun t : State Carrier => t.mem "input1" i) tEq
    exact tFrame.trans ((newMlaKeyScoreGradRound_frame 131072 Bool.true rest middle "input1" i
      (Or.inl (by decide))).trans (hFrame.trans (newMlaKeyMaskGradient_frame 131072 Bool.true rest s "input1" i
      (Or.inl (by decide)))))

theorem newMlaQuery_gradients (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (queryUpstream i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaQueryGradientPrefix s t ∧
      (∀ j : Fin 128, (t.mem "candidate_vto_copy_3" (5*128+j.val)).read .bf16 = value16 (zero16)) ∧
      (∀ i, t.mem "input1" i=s.mem "input1" i) := by
  obtain ⟨dot,head,probs,dp,left⟩ := newMlaQuery_published_dp rest s inputs upstream
  obtain ⟨soft,mid,words,center⟩ := newMlaQuery_backward_softmax rest dot (probs 5) (dp 5)
  obtain ⟨out,tail,grad,right⟩ := newMlaQuery_finalize_gradients rest soft words
  refine ⟨out,?_,grad,fun i=>(right i).trans ((center i).trans (left i))⟩
  simpa only [newMlaQueryGradientPrefix,List.append_assoc] using head.concat (mid.concat tail)

#axiomsClean newMlaQuery_published_dp
#axiomsClean newMlaQuery_backward_softmax
#axiomsClean newMlaQuery_finalize_gradients
#axiomsClean newMlaQuery_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
