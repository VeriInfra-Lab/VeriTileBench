import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.SymbolicCells
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeySoftmaxGradientWord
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

def oldMlaKeyGradientPrefix : List ComputeStmt :=
  oldMlaKeyProbabilityPrefix ++ (oldMlaKeyScoreGradDot.surfaceBody ++ (oldMlaKeyScoreGradWiden.surfaceBody ++ (oldMlaKeySoftmaxGradient.surfaceBody ++ (oldMlaKeyScoreGradRound.surfaceBody ++ (oldMlaKeyScoreGradScale.surfaceBody)))))

private theorem runWiden (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (q j : Fin 128), (s.mem "vbmm_2" (q.val*128+j.val)).read .bf16 =
      value16 (KeyGradient.upstreamBF q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyScoreGradWidenWidth n).surfaceBody s t ∧
      (∀ (q j : Fin 128), q.val*128+j.val < n →
        (t.mem "vto_copy_2" (q.val*128+j.val)).read .real = value32 (KeyGradient.upstreamWord q j)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy_2" → t.mem r i = s.mem r i) := by
  let result := oldMlaKeyScoreGradWidenRun n Bool.true rest s
  have safe := oldMlaKeyScoreGradWiden_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q j inside
    exact (read_cell (d:=.real) (oldMlaKeyScoreGradWiden_word_at n rest s q j inside _ (incoming q j))).trans
      (congrArg value32 (KeyGradient.widen_seed q j))
  · intro r i other
    exact oldMlaKeyScoreGradWiden_frame n Bool.true rest s r i (Or.inl other)

private theorem runSoftmax (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ (q j : Fin 128), (s.mem "vsoftmax" (q.val*128+j.val)).read .real =
      value32 (KeyGradient.probability32 Bool.false q j))
    (dp : ∀ (q j : Fin 128), (s.mem "vto_copy_2" (q.val*128+j.val)).read .real =
      value32 (KeyGradient.upstreamWord q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeySoftmaxGradientWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n →
        (t.mem "vsoftmax_backward_data" (q.val*128)).read .real = value32 (if Bool.false = Bool.false ∧ q.val = 1 then KeyGradient.quarter else zero32)) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let M := profile Bool.true rest
  let result := oldMlaKeySoftmaxGradientRun n M s
  have safe := oldMlaKeySoftmaxGradient_safe n M s keyBounds
    (by decide +kernel) (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨result.val, ⟨result.property,safe⟩,
    fun q inside => read_cell (d:=.real) (oldMlaKeySoftmaxGradient_first_key_at n rest s q inside (probs q) (dp q)),
    fun i => oldMlaKeySoftmaxGradient_frame n M s "input0" i (Or.inl (by decide))⟩

private theorem runRound (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ q : Fin 128, (s.mem "vsoftmax_backward_data" (q.val*128)).read .real = value32 (if Bool.false = Bool.false ∧ q.val = 1 then KeyGradient.quarter else zero32)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyScoreGradRoundWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n → (t.mem "vto_copy_3" (q.val*128)).read .bf16 = value16 (FP.cast .bf16 .ieeeValue (if q.val=1 then KeyGradient.quarter else zero32))) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let result := oldMlaKeyScoreGradRoundRun n Bool.true rest s
  have safe := oldMlaKeyScoreGradRound_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q inside
    have atZero : q.val*128+(0 : Fin 128).val < n := by simpa only [Fin.val_zero,Nat.add_zero] using inside
    have cell := oldMlaKeyScoreGradRound_word_at n rest s q 0 atZero (if q.val=1 then KeyGradient.quarter else zero32)
      (by simpa only [true_and, Fin.val_zero,Nat.add_zero] using incoming q)
    simpa only [ Fin.val_zero,Nat.add_zero] using read_cell (d:=.bf16) cell
  · intro i
    exact oldMlaKeyScoreGradRound_frame n Bool.true rest s "input0" i (Or.inl (by decide))

private theorem runScale (n : Nat) (fit : n ≤ 131072) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ q : Fin 128, (s.mem "vto_copy_3" (q.val*128)).read .bf16 = value16 (FP.cast .bf16 .ieeeValue (if q.val=1 then KeyGradient.quarter else zero32))) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyScoreGradScaleWidth n).surfaceBody s t ∧
      (∀ q : Fin 128, q.val*128 < n → (t.mem "vmul_1" (q.val*128)).read .bf16 = value16 (KeyGradient.oldScaledColumn q)) ∧
      (∀ i, t.mem "input0" i = s.mem "input0" i) := by
  let result := oldMlaKeyScoreGradScaleRun n Bool.true rest s
  have safe := oldMlaKeyScoreGradScale_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨result.val, ⟨result.property,safe⟩, ?_, ?_⟩
  · intro q inside
    have atZero : q.val*128+(0 : Fin 128).val < n := by simpa only [Fin.val_zero,Nat.add_zero] using inside
    have cell := oldMlaKeyScoreGradScale_word_at n rest s q 0 atZero _
      (by simpa only [ Fin.val_zero,Nat.add_zero] using incoming q)
    simpa only [KeyGradient.oldScaledColumn, Fin.val_zero,Nat.add_zero] using read_cell (d:=.bf16) cell
  · intro i
    exact oldMlaKeyScoreGradScale_frame n Bool.true rest s "input0" i (Or.inl (by decide))

#axiomsClean runWiden
#axiomsClean runSoftmax
#axiomsClean runRound
#axiomsClean runScale

theorem oldMlaKey_published_dp (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (upstreamInput i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyProbabilityPrefix ++ (oldMlaKeyScoreGradDot.surfaceBody ++ oldMlaKeyScoreGradWiden.surfaceBody)) s t ∧
      (∀ (q j : Fin 128), (t.mem "vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.false q j)) ∧
      (∀ (q j : Fin 128), (t.mem "vto_copy_2" (q.val*128+j.val)).read .real=value32 (KeyGradient.upstreamWord q j)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  let M := profile Bool.true rest
  obtain ⟨soft,pTrace,pWords,pFrame⟩ := oldMlaKey_probabilities rest s inputs
  obtain ⟨dot,dTrace,dFrame,dCells⟩ := oldMlaKeyScoreGradDot_execution Bool.true rest soft keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have gWord (i : Nat) : (soft.mem "input3" i).read .bf16=value16 (upstreamInput i) := by
    rw [pFrame "input3" (by decide) i]
    exact upstream i
  have vWord (i : Nat) : (soft.mem "input2" i).read .bf16=value16 (valueInput i) := by
    rw [pFrame "input2" (by decide) i]
    exact inputs.value i
  have firstGrad (q j : Fin 128) :
      (dot.mem "vbmm_2" (q.val*128+j.val)).read .bf16=value16 (KeyGradient.upstreamBF q j) := by
    have w := (dCells 0 (by decide) (q,j,PUnit.unit)).trans
      (oldMlaKeyScoreGradDot_word rest soft q j gWord vWord)
    simpa only [dotOffset,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) w
  obtain ⟨wide, trace, dp, frame⟩ := runWiden 131072 (Nat.le_refl _) rest dot firstGrad
  have fits (q j : Fin 128) : q.val*128+j.val < 131072 := (by have hq := q.isLt; have hj := j.isLt; omega)
  have probs (q j : Fin 128) :
      (wide.mem "vsoftmax" (q.val*128+j.val)).read .real =
        value32 (KeyGradient.probability32 Bool.false q j) := by
    rw [frame "vsoftmax" _ (by decide), dFrame "vsoftmax" _ (Or.inl (by decide))]
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWords 0 q j
  refine ⟨wide, pTrace.concat (dTrace.concat trace), probs, (fun q j => dp q j (fits q j)), ?_⟩
  intro i
  rw [frame "input0" i (by decide), dFrame "input0" i (Or.inl (by decide))]
  exact pFrame "input0" (by decide) i

theorem oldMlaKey_backward_softmax (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ (q j : Fin 128), (s.mem "vsoftmax" (q.val*128+j.val)).read .real=value32 (KeyGradient.probability32 Bool.false q j))
    (dp : ∀ (q j : Fin 128), (s.mem "vto_copy_2" (q.val*128+j.val)).read .real=value32 (KeyGradient.upstreamWord q j)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaKeySoftmaxGradient.surfaceBody s t ∧
      (∀ q : Fin 128, (t.mem "vsoftmax_backward_data" (q.val*128)).read .real=value32 (if Bool.false=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  obtain ⟨out, trace, words, frame⟩ := runSoftmax 131072 (Nat.le_refl _) rest s probs dp
  have fits (q : Fin 128) : q.val*128 < 131072 := (by have hq := q.isLt;  omega)
  exact ⟨out, trace, (fun q => words q (fits q)), frame⟩

theorem oldMlaKey_finalize_gradients (rest : Algebra Carrier) (s : State Carrier)
    (dScore : ∀ q : Fin 128, (s.mem "vsoftmax_backward_data" (q.val*128)).read .real=value32 (if Bool.false=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyScoreGradRound.surfaceBody ++ oldMlaKeyScoreGradScale.surfaceBody) s t ∧
      (∀ q : Fin 128, (t.mem "vmul_1" (q.val*128)).read .bf16=value16 (KeyGradient.oldScaledColumn q)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  have fits (q : Fin 128) : q.val*128 < 131072 := (by have hq := q.isLt;  omega)
  obtain ⟨middle, head, readWord, sourceFrame⟩ := runRound 131072 (Nat.le_refl _) rest s dScore
  obtain ⟨out, tail, words, targetFrame⟩ := runScale 131072 (Nat.le_refl _) rest middle
    (fun q => readWord q (fits q))
  exact ⟨out, head.concat tail, (fun q => words q (fits q)), fun i => (targetFrame i).trans (sourceFrame i)⟩

theorem oldMlaKey_gradients (rest : Algebra Carrier) (s : State Carrier)
    (inputs : ForwardInputs s) (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (upstreamInput i)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaKeyGradientPrefix s t ∧
      (∀ q : Fin 128, (t.mem "vmul_1" (q.val*128)).read .bf16=value16 (KeyGradient.oldScaledColumn q)) ∧
      (∀ i, t.mem "input0" i=s.mem "input0" i) := by
  obtain ⟨dot,head,probs,dp,left⟩ := oldMlaKey_published_dp rest s inputs upstream
  obtain ⟨soft,mid,words,center⟩ := oldMlaKey_backward_softmax rest dot probs dp
  obtain ⟨out,tail,grad,right⟩ := oldMlaKey_finalize_gradients rest soft words
  refine ⟨out,?_,grad,fun i=>(right i).trans ((center i).trans (left i))⟩
  simpa only [oldMlaKeyGradientPrefix,List.append_assoc] using head.concat (mid.concat tail)

#axiomsClean oldMlaKey_published_dp
#axiomsClean oldMlaKey_backward_softmax
#axiomsClean oldMlaKey_finalize_gradients
#axiomsClean oldMlaKey_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
