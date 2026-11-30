import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.SymbolicCells
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeySoftmaxGradientWord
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

def newMlaKeyGradientPrefix : List ComputeStmt :=
  newMlaKeyProbabilityPrefix ++ (newMlaKeyScoreGradDot.surfaceBody ++ (newMlaKeyScoreGradWiden.surfaceBody ++ (newMlaKeySoftmaxGradient.surfaceBody ++ (newMlaKeyMaskGradient.surfaceBody ++ (newMlaKeyScoreGradRound.surfaceBody)))))

private theorem runWiden (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (q j : Fin 128), (s.mem "candidate_vbmm_1" (q.val*128+j.val)).read .bf16 =
      value16 (KeyGradient.upstreamBF q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyScoreGradWidenWidth n).surfaceBody s t ∧
      (∀ (q j : Fin 128), q.val*128+j.val < n →
        (t.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real = value32 (KeyGradient.upstreamWord q j)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy_2" → t.mem r i = s.mem r i) := by
  let result := newMlaKeyScoreGradWidenRun n Bool.true rest s
  have safe := newMlaKeyScoreGradWiden_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q j inside
    exact (read_cell (d:=.real) (newMlaKeyScoreGradWiden_word_at n rest s q j inside _ (incoming q j))).trans
      (congrArg value32 (KeyGradient.widen_seed q j))
  · intro r i other
    exact newMlaKeyScoreGradWiden_frame n Bool.true rest s r i (Or.inl other)

private theorem runSoftmax (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ (q j : Fin 128), (s.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real =
      value32 (KeyGradient.probability32 Bool.true q j))
    (dp : ∀ (q j : Fin 128), (s.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real =
      value32 (KeyGradient.upstreamWord q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeySoftmaxGradientWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n →
        (t.mem "candidate_vsoftmax_backward_data" (q.val*128)).read .real = value32 (if Bool.true = Bool.false ∧ q.val = 1 then KeyGradient.quarter else zero32)) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let M := profile Bool.true rest
  let result := newMlaKeySoftmaxGradientRun n M s
  have safe := newMlaKeySoftmaxGradient_safe n M s keyBounds
    (by decide +kernel) (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨result.val, ⟨result.property,safe⟩,
    fun q inside => read_cell (d:=.real) (newMlaKeySoftmaxGradient_first_key_at n rest s q inside (probs q) (dp q)),
    fun i => newMlaKeySoftmaxGradient_frame n M s "input0" i (Or.inl (by decide))⟩

private theorem runMask (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ q : Fin 128, (s.mem "candidate_vsoftmax_backward_data" (q.val*128)).read .real = value32 (if Bool.true = Bool.false ∧ q.val = 1 then KeyGradient.quarter else zero32)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyMaskGradientWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n → (t.mem "candidate_vmasked_fill_1" (q.val*128)).read .real = value32 zero32) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let result := newMlaKeyMaskGradientRun n Bool.true rest s
  have safe := newMlaKeyMaskGradient_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q inside
    have atZero : q.val*128+(0 : Fin 128).val < n := by simpa only [Fin.val_zero,Nat.add_zero] using inside
    have cell := newMlaKeyMaskGradient_word_at n rest s q 0 atZero
      (by simpa only [(show Bool.true ≠ Bool.false by decide), false_and, if_false, Fin.val_zero,Nat.add_zero] using incoming q)
    simpa only [ Fin.val_zero,Nat.add_zero] using read_cell (d:=.real) cell
  · intro i
    exact newMlaKeyMaskGradient_frame n Bool.true rest s "input0" i (Or.inl (by decide))

private theorem runRound (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ q : Fin 128, (s.mem "candidate_vmasked_fill_1" (q.val*128)).read .real = value32 zero32) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyScoreGradRoundWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n → (t.mem "candidate_vto_copy_3" (q.val*128)).read .bf16 = value16 zero16) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let result := newMlaKeyScoreGradRoundRun n Bool.true rest s
  have safe := newMlaKeyScoreGradRound_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q inside
    have atZero : q.val*128+(0 : Fin 128).val < n := by simpa only [Fin.val_zero,Nat.add_zero] using inside
    have cell := newMlaKeyScoreGradRound_word_at n rest s q 0 atZero zero32
      (by simpa only [ Fin.val_zero,Nat.add_zero] using incoming q)
    simpa only [(show FP.cast .bf16 .ieeeValue zero32 = zero16 by decide +kernel), Fin.val_zero,Nat.add_zero] using read_cell (d:=.bf16) cell
  · intro i
    exact newMlaKeyScoreGradRound_frame n Bool.true rest s "input0" i (Or.inl (by decide))

#axiomsClean runWiden
#axiomsClean runSoftmax
#axiomsClean runMask
#axiomsClean runRound

theorem newMlaKey_published_dp (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (upstreamInput i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyProbabilityPrefix ++ (newMlaKeyScoreGradDot.surfaceBody ++ newMlaKeyScoreGradWiden.surfaceBody)) s t ∧
      (∀ (q j : Fin 128), (t.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.true q j)) ∧
      (∀ (q j : Fin 128), (t.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real=value32 (KeyGradient.upstreamWord q j)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  let M := profile Bool.true rest
  obtain ⟨soft,pTrace,pWords,pFrame⟩ := newMlaKey_probabilities rest s inputs
  obtain ⟨dot,dTrace,dFrame,dCells⟩ := newMlaKeyScoreGradDot_execution Bool.true rest soft keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gWord (i : Nat) : (soft.mem "input3" i).read .bf16=value16 (upstreamInput i) := by
    rw [pFrame "input3" (by decide) i]
    exact upstream i
  have vWord (i : Nat) : (soft.mem "input2" i).read .bf16=value16 (valueInput i) := by
    rw [pFrame "input2" (by decide) i]
    exact inputs.value i
  have firstGrad (q j : Fin 128) :
      (dot.mem "candidate_vbmm_1" (q.val*128+j.val)).read .bf16=value16 (KeyGradient.upstreamBF q j) := by
    have w := (dCells 0 (by decide) (q,j,PUnit.unit)).trans
      (newMlaKeyScoreGradDot_word rest soft q j gWord vWord)
    simpa only [dotOffset,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) w
  obtain ⟨wide, trace, dp, frame⟩ := runWiden 131072 (Nat.le_refl _) rest dot firstGrad
  have fits (q j : Fin 128) : q.val*128+j.val < 131072 := (by have hq := q.isLt; have hj := j.isLt; omega)
  have probs (q j : Fin 128) :
      (wide.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real =
        value32 (KeyGradient.probability32 Bool.true q j) := by
    rw [frame "candidate_vsoftmax" _ (by decide), dFrame "candidate_vsoftmax" _ (Or.inl (by decide))]
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWords 0 q j
  refine ⟨wide, pTrace.concat (dTrace.concat trace), probs, (fun q j => dp q j (fits q j)), ?_⟩
  intro i
  rw [frame "input0" i (by decide), dFrame "input0" i (Or.inl (by decide))]
  exact pFrame "input0" (by decide) i

theorem newMlaKey_backward_softmax (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ (q j : Fin 128), (s.mem "candidate_vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.true q j))
    (dp : ∀ (q j : Fin 128), (s.mem "candidate_vto_copy_2" (q.val*128+j.val)).read .real=value32 (KeyGradient.upstreamWord q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaKeySoftmaxGradient.surfaceBody s t ∧
      (∀ q : Fin 128, (t.mem "candidate_vsoftmax_backward_data" (q.val*128)).read .real=value32 (if Bool.true=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  obtain ⟨out, trace, words, frame⟩ := runSoftmax 131072 (Nat.le_refl _) rest s probs dp
  have fits (q : Fin 128) : q.val*128 < 131072 := (by have hq := q.isLt;  omega)
  exact ⟨out, trace, (fun q => words q (fits q)), frame⟩

theorem newMlaKey_finalize_gradients (rest : Algebra Carrier) (s : State Carrier)
    (dScore : ∀ q : Fin 128, (s.mem "candidate_vsoftmax_backward_data" (q.val*128)).read .real=value32 (if Bool.true=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyMaskGradient.surfaceBody ++ newMlaKeyScoreGradRound.surfaceBody) s t ∧
      (∀ q : Fin 128, (t.mem "candidate_vto_copy_3" (q.val*128)).read .bf16=value16 (zero16)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  have fits (q : Fin 128) : q.val*128 < 131072 := (by have hq := q.isLt;  omega)
  obtain ⟨middle, head, readWord, sourceFrame⟩ := runMask 131072 (Nat.le_refl _) rest s dScore
  obtain ⟨out, tail, words, targetFrame⟩ := runRound 131072 (Nat.le_refl _) rest middle
    (fun q => readWord q (fits q))
  exact ⟨out, head.concat tail, (fun q => words q (fits q)), fun i => (targetFrame i).trans (sourceFrame i)⟩

theorem newMlaKey_gradients (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (upstreamInput i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaKeyGradientPrefix s t ∧
      (∀ q : Fin 128, (t.mem "candidate_vto_copy_3" (q.val*128)).read .bf16=value16 (zero16)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  obtain ⟨dot,head,probs,dp,left⟩ := newMlaKey_published_dp rest s inputs upstream
  obtain ⟨soft,mid,words,center⟩ := newMlaKey_backward_softmax rest dot probs dp
  obtain ⟨out,tail,grad,right⟩ := newMlaKey_finalize_gradients rest soft words
  refine ⟨out,?_,grad,fun i=>(right i).trans ((center i).trans (left i))⟩
  simpa only [newMlaKeyGradientPrefix,List.append_assoc] using head.concat (mid.concat tail)

#axiomsClean newMlaKey_published_dp
#axiomsClean newMlaKey_backward_softmax
#axiomsClean newMlaKey_finalize_gradients
#axiomsClean newMlaKey_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
