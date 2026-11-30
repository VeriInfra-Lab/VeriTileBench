import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardScores
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardSoftmaxWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardRoundRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody newForwardSoftmaxRun newForwardRoundRun

def newForwardProbabilityPrefix : List ComputeStmt :=
  newForwardScorePrefix ++ (newForwardSoftmax.surfaceBody ++ newForwardRound.surfaceBody)

private theorem runSoftmax (n : Nat) (fit : n ≤ 524288) (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (j : Fin 128),
      (s.mem "candidate_vmasked_fill" (g.val * 16384 + j.val)).read .real =
        value32 (scoreAt Bool.false Bool.true j.val)) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) (newForwardSoftmaxWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), g.val * 16384 + j.val < n →
        (t.mem "candidate_vsoftmax" (g.val * 16384 + j.val)).read .real =
          value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true))) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := newForwardSoftmaxRun n (profile Bool.false rest) s
  have safe := newForwardSoftmax_safe n (profile Bool.false rest) s (forwardBounds Bool.false)
    (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g j inside => read_cell (newForwardSoftmax_p_at n rest s g j inside (scores g)),
    fun i => newForwardSoftmax_frame n (profile Bool.false rest) s "input2" i (Or.inl (by decide))⟩

private theorem runRound (n : Nat) (fit : n ≤ 524288) (rest : Algebra Carrier) (s : State Carrier)
    (incoming : ∀ (g : Fin 32) (j : Fin 128),
      (s.mem "candidate_vsoftmax" (g.val * 16384 + j.val)).read .real =
        value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true))) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) (newForwardRoundWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (j : Fin 128), g.val * 16384 + j.val < n →
        (t.mem "candidate_vto_copy_1" (g.val * 16384 + j.val)).read .bf16 =
          value16 (probabilityAt Bool.true j.val)) ∧
      (∀ i, t.mem "input2" i = s.mem "input2" i) := by
  let next := newForwardRoundRun n Bool.false rest s
  have safe := newForwardRound_safe n Bool.false rest s (forwardBounds Bool.false)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g j inside => read_cell (newForwardRound_row_at n rest s g j inside (incoming g j)),
    fun i => newForwardRound_frame n Bool.false rest s "input2" i (Or.inl (by decide))⟩

theorem newForward_probabilities (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) newForwardProbabilityPrefix s t ∧
      (∀ (g : Fin 32) (j : Fin 128), (t.mem "candidate_vto_copy_1" (g.val*16384+j.val)).read .bf16 =
        value16 (probabilityAt Bool.true j.val)) ∧
      (∀ i, (t.mem "input2" i).read .bf16=value16 (valueInput i)) := by
  obtain ⟨scored, scoreTrace, scores, scoreFrame⟩ := newForward_scores rest s inputs
  obtain ⟨soft, softTrace, softWords, softFrame⟩ := runSoftmax 524288 (Nat.le_refl _) rest scored scores
  obtain ⟨rounded, roundTrace, words, roundFrame⟩ := runRound 524288 (Nat.le_refl _) rest soft
    (fun g j => softWords g j (newForwardSoftmax_first_fits g j))
  refine ⟨rounded, scoreTrace.concat (softTrace.concat roundTrace),
    (fun g j => words g j (newForwardSoftmax_first_fits g j)), ?_⟩
  intro i
  rw [roundFrame i, softFrame i, scoreFrame i]
  exact inputs.value i

#axiomsClean runSoftmax
#axiomsClean runRound
#axiomsClean newForward_probabilities

end
end VeriTile.Triton.FP.BaddbmmMask
