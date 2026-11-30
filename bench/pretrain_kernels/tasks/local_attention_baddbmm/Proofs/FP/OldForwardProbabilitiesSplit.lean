import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardSoftmaxWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardRoundRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldForwardSoftmaxRun oldForwardRoundRun

def oldForwardProbabilityPrefix : List ComputeStmt :=
  oldForwardScorePrefix ++ (oldForwardSoftmax.surfaceBody ++ oldForwardRound.surfaceBody)

private theorem runSoftmax (n : Nat) (fit : n ≤ 524288) (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (j : Fin 128),
      (s.mem "vto_copy" (g.val * 16384 + j.val)).read .real =
        value32 (scoreAt Bool.false Bool.false j.val)) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) (oldForwardSoftmaxWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), g.val * 16384 + j.val < n →
        (t.mem "vsoftmax" (g.val * 16384 + j.val)).read .real =
          value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := oldForwardSoftmaxRun n (profile Bool.false rest) s
  have safe := oldForwardSoftmax_safe n (profile Bool.false rest) s (forwardBounds Bool.false)
    (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g j inside => read_cell (oldForwardSoftmax_p_at n rest s g j inside (scores g)),
    fun i => oldForwardSoftmax_frame n (profile Bool.false rest) s "input2" i (Or.inl (by decide))⟩

private theorem runRound (n : Nat) (fit : n ≤ 524288) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (g : Fin 32) (j : Fin 128),
      (s.mem "vsoftmax" (g.val * 16384 + j.val)).read .real =
        value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) (oldForwardRoundWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), g.val * 16384 + j.val < n →
        (t.mem "vto_copy_1" (g.val * 16384 + j.val)).read .bf16 =
          value16 (probabilityAt Bool.false j.val)) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := oldForwardRoundRun n Bool.false rest s
  have safe := oldForwardRound_safe n Bool.false rest s (forwardBounds Bool.false)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g j inside => read_cell (oldForwardRound_row_at n rest s g j inside (incoming g j)),
    fun i => oldForwardRound_frame n Bool.false rest s "input2" i (Or.inl (by decide))⟩

theorem oldForward_softmax_stage (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (j : Fin 128),
      (s.mem "vto_copy" (g.val*16384+j.val)).read .real=value32 (scoreAt Bool.false Bool.false j.val)) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) oldForwardSoftmax.surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), (t.mem "vsoftmax" (g.val*16384+j.val)).read .real =
        value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨t, ran, result, frame⟩ := runSoftmax 524288 (Nat.le_refl _) rest s scores
  exact ⟨t, ran, (fun g j => result g j (oldForwardSoftmax_first_fits g j)), frame⟩

theorem oldForward_round_stage (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (g : Fin 32) (j : Fin 128), (s.mem "vsoftmax" (g.val*16384+j.val)).read .real =
      value32 (FP.div .ieeeValue (exponentAt Bool.false j.val) (denomWord Bool.false))) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) oldForwardRound.surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+j.val)).read .bf16 =
        value16 (probabilityAt Bool.false j.val)) ∧ (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨t, ran, result, frame⟩ := runRound 524288 (Nat.le_refl _) rest s incoming
  exact ⟨t, ran, (fun g j => result g j (oldForwardSoftmax_first_fits g j)), frame⟩

theorem oldForward_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) oldForwardProbabilityPrefix s t ∧
      (∀ (g : Fin 32) (j : Fin 128), (t.mem "vto_copy_1" (g.val*16384+j.val)).read .bf16 =
        value16 (probabilityAt Bool.false j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  obtain ⟨scored, scoreTrace, scores, scoreFrame⟩ := oldForward_scores rest s inputs
  obtain ⟨soft, softTrace, softWords, softFrame⟩ := runSoftmax 524288 (Nat.le_refl _) rest scored scores
  obtain ⟨rounded, roundTrace, words, roundFrame⟩ := runRound 524288 (Nat.le_refl _) rest soft
    (fun g j => softWords g j (oldForwardSoftmax_first_fits g j))
  refine ⟨rounded, scoreTrace.concat (softTrace.concat roundTrace),
    (fun g j => words g j (oldForwardSoftmax_first_fits g j)), ?_⟩
  intro i
  rw [roundFrame i, softFrame i, scoreFrame i]
  exact inputs.value i

#axiomsClean runSoftmax
#axiomsClean runRound
#axiomsClean oldForward_softmax_stage
#axiomsClean oldForward_round_stage
#axiomsClean oldForward_probabilities
end
end VeriTile.Triton.FP.BaddbmmMask
