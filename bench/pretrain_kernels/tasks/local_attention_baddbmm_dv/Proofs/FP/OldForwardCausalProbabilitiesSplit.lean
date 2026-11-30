import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardCausalScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardSoftmaxCausalWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardRoundCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldForwardSoftmaxRun oldForwardRoundRun

def oldForwardCausalProbabilityPrefix : List ComputeStmt :=
  oldForwardCausalScorePrefix ++ (oldForwardSoftmax.surfaceBody ++ oldForwardRound.surfaceBody)

private theorem runCausalSoftmax (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (scores : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
        value32 (Causal.score Bool.false Bool.false q j)) :
    ∃ t, Trace (profile Bool.false rest) (valueBounds Bool.false)
      (oldForwardSoftmaxWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vsoftmax" (g.val * 16384 + q.val * 128 + j.val)).read .real =
          value32 (FP.div .ieeeValue (Causal.exponent Bool.false q j) (Causal.countWord (Causal.count Bool.false q)))) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := oldForwardSoftmaxRun n (profile Bool.false rest) s
  have safe := oldForwardSoftmax_safe n (profile Bool.false rest) s (valueBounds Bool.false)
    (by decide +kernel) (widthFit.trans (by decide +kernel))
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldForwardSoftmax_causal_p_at n rest s g q j inside (scores g q)),
    fun i => oldForwardSoftmax_frame n (profile Bool.false rest) s "input2" i (Or.inl (by decide))⟩

private theorem runCausalRound (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (probabilities : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vsoftmax" (g.val * 16384 + q.val * 128 + j.val)).read .real =
        value32 (FP.div .ieeeValue (Causal.exponent Bool.false q j) (Causal.countWord (Causal.count Bool.false q)))) :
    ∃ t, Trace (profile Bool.false rest) (valueBounds Bool.false)
      (oldForwardRoundWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vto_copy_1" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
          value16 (Causal.prob Bool.false q j)) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := oldForwardRoundRun n Bool.false rest s
  have safe := oldForwardRound_safe n Bool.false rest s (valueBounds Bool.false)
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldForwardRound_causal_cell_at n rest s g q j inside (probabilities g q j)),
    fun i => oldForwardRound_frame n Bool.false rest s "input2" i (Or.inl (by decide))⟩

theorem oldForward_causal_softmax_stage (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real=value32 (Causal.score Bool.false Bool.false q j)) :
    ∃ t, Trace (profile Bool.false rest) (valueBounds Bool.false) oldForwardSoftmax.surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vsoftmax" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (FP.div .ieeeValue (Causal.exponent Bool.false q j) (Causal.countWord (Causal.count Bool.false q)))) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨out, ran, softWords, softFrame⟩ := runCausalSoftmax 524288 rest s (Nat.le_refl _) scores
  exact ⟨out, ran, (fun g q j => softWords g q j (oldForwardSoftmax_causal_fits g q j)), softFrame⟩

theorem oldForward_causal_round_stage (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (g : Fin 32) (q j : Fin 128), (s.mem "vsoftmax" (g.val*16384+q.val*128+j.val)).read .real =
      value32 (FP.div .ieeeValue (Causal.exponent Bool.false q j) (Causal.countWord (Causal.count Bool.false q)))) :
    ∃ t, Trace (profile Bool.false rest) (valueBounds Bool.false) oldForwardRound.surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (Causal.prob Bool.false q j)) ∧ (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨out, ran, roundedWords, roundedFrame⟩ := runCausalRound 524288 rest s (Nat.le_refl _) incoming
  exact ⟨out, ran, (fun g q j => roundedWords g q j (oldForwardSoftmax_causal_fits g q j)), roundedFrame⟩

theorem oldForward_causal_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false rest) (valueBounds Bool.false) oldForwardCausalProbabilityPrefix s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (Causal.prob Bool.false q j)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  obtain ⟨scored, scoreTrace, scoreWords, scoreFrame⟩ := oldForward_causal_scores rest s inputs
  obtain ⟨soft, softTrace, softWords, softFrame⟩ :=
    runCausalSoftmax 524288 rest scored (Nat.le_refl _) scoreWords
  obtain ⟨prob, probTrace, probWords, probFrame⟩ :=
    runCausalRound 524288 rest soft (Nat.le_refl _)
      (fun g q j => softWords g q j (oldForwardSoftmax_causal_fits g q j))
  refine ⟨prob, scoreTrace.concat (softTrace.concat probTrace),
    (fun g q j => probWords g q j (oldForwardSoftmax_causal_fits g q j)), ?_⟩
  intro i
  rw [probFrame i, softFrame i, scoreFrame i]
  exact inputs.value i

#axiomsClean runCausalSoftmax
#axiomsClean runCausalRound
#axiomsClean oldForward_causal_softmax_stage
#axiomsClean oldForward_causal_round_stage
#axiomsClean oldForward_causal_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
