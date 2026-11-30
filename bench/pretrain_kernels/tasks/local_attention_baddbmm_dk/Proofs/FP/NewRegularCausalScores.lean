import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreInputs
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreCapacity
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.NewForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewForwardWidenCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewForwardMaskCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewForwardFillCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody newForwardWidenRun newForwardMaskRun newForwardFillRun

def newRegularCausalScorePrefix : List ComputeStmt :=
  newForwardScoreDot.surfaceBody ++ (newForwardWiden.surfaceBody ++ (newForwardMask.surfaceBody ++ (newForwardFill.surfaceBody)))


private theorem runCausalWiden (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (scaled : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "candidate_vbaddbmm" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (scaledBF16 Bool.false Bool.true)) :
    ∃ t, Trace (profile Bool.false rest) bounds
      (newForwardWidenWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "candidate_vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
          value32 (scoreWord Bool.false Bool.true)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vto_copy" → t.mem r i = s.mem r i) := by
  let next := newForwardWidenRun n Bool.false rest s
  have safe := newForwardWiden_safe n Bool.false rest s bounds
    (widthFit.trans cap.newWiden) cap.newDot
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (newForwardWiden_causal_cell_at n rest s g q j inside (scaled g q j)),
    fun r i other => newForwardWiden_frame n Bool.false rest s r i (Or.inl other)⟩

private theorem runCausalMask (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier) :
    ∃ t, Trace (profile Bool.false rest) bounds newForwardMask.surfaceBody s t ∧
      (∀ q j : Fin 128, (t.mem "candidate_vtriu" (q.val * 128 + j.val)).read .bool =
        Causal.masked q j) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vtriu" → t.mem r i = s.mem r i) := by
  let next := newForwardMaskRun 16384 Bool.false rest s
  have safe := newForwardMask_safe 16384 Bool.false rest s bounds cap.newMask
  have maskWord (q j : Fin 128) :
      (next.val.mem "candidate_vtriu" (q.val * 128 + j.val)).read .bool = Causal.masked q j := by
    simpa only [Fin.val_zero, Nat.zero_mul, Nat.zero_add] using
      read_cell (newForwardMask_causal_cell rest s 0 q j)
  exact ⟨next.val, ⟨next.property, safe⟩, maskWord,
    fun r i other => newForwardMask_frame 16384 Bool.false rest s r i (Or.inl other)⟩

private theorem runCausalFill (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (mask : ∀ q j : Fin 128, (s.mem "candidate_vtriu" (q.val * 128 + j.val)).read .bool =
      Causal.masked q j)
    (scores : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "candidate_vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
        value32 (scoreWord Bool.false Bool.true)) :
    ∃ t, Trace (profile Bool.false rest) bounds
      (newForwardFillWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "candidate_vmasked_fill" (g.val * 16384 + q.val * 128 + j.val)).read .real =
          value32 (Causal.score Bool.false Bool.true q j)) ∧
      (∀ (r : RegionName) i, r ≠ "candidate_vmasked_fill" → t.mem r i = s.mem r i) := by
  let next := newForwardFillRun n Bool.false rest s
  have safe := newForwardFill_safe n Bool.false rest s bounds
    (widthFit.trans cap.newFilled) cap.newMask cap.newWiden
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (newForwardFill_causal_cell_at n rest s g q j inside (mask q j) (scores g q j)),
    fun r i other => newForwardFill_frame n Bool.false rest s r i (Or.inl other)⟩

private theorem candidateScoreAddress (g : Fin 32) (q j : Fin 128) :
    g.val * 16384 + q.val * 128 + j.val < 524288 := by
  have hg := g.isLt
  have hq := q.isLt
  have hj := j.isLt
  omega

theorem newRegular_causal_scores (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier) (inputs : RegularScoreInputs s) :
    ∃ t, Trace (profile Bool.false rest) bounds newRegularCausalScorePrefix s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.false Bool.true q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨dot, dotTrace, dotFrame, dotCell⟩ :=
    newForwardScoreDot_execution Bool.false rest s bounds
      cap.query cap.key cap.newDot
  have qWord (i : Nat) : (s.mem "input0" i).read .bf16=value16 qUniform := by
    exact inputs.query i
  have kWord (i : Nat) : (s.mem "input1" i).read .bf16=value16 kUniform := by
    exact inputs.key i
  have dotRead (g : Fin 32) (q j : Fin 128) :
      (dot.mem "candidate_vbaddbmm" (g.val*16384+q.val*128+j.val)).read .bf16=value16 (scaledBF16 Bool.false Bool.true) := by
    let ij : TileIndex [128,128] := (q,j,PUnit.unit)
    have cell := (dotCell g.val g.isLt ij).trans
      (newForwardScoreDot_word rest s g.val ij qWord kWord)
    have addr : dotOffset g.val ij=g.val*16384+q.val*128+j.val := by
      unfold ij dotOffset
      rfl
    rw [addr] at cell
    exact read_cell (d:=.bf16) cell
  obtain ⟨wide, wideTrace, scoreWords, wideFrame⟩ :=
    runCausalWiden bounds cap 524288 rest dot (Nat.le_refl _) dotRead
  obtain ⟨mask, maskTrace, maskWords, maskFrame⟩ := runCausalMask bounds cap rest wide
  have scores (g : Fin 32) (q j : Fin 128) :
      (mask.mem "candidate_vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
        value32 (scoreWord Bool.false Bool.true) := by
    rw [maskFrame "candidate_vto_copy" _ (by decide)]
    exact scoreWords g q j (candidateScoreAddress g q j)
  obtain ⟨fill, fillTrace, filled, fillFrame⟩ :=
    runCausalFill bounds cap 524288 rest mask (Nat.le_refl _) maskWords scores
  refine ⟨fill, dotTrace.concat (wideTrace.concat (maskTrace.concat fillTrace)),
    (fun g q j => filled g q j (candidateScoreAddress g q j)), ?_⟩
  intro i
  exact (fillFrame "input2" i (by decide)).trans ((maskFrame "input2" i (by decide)).trans
    ((wideFrame "input2" i (by decide)).trans (dotFrame "input2" i (Or.inl (by decide)))))

#axiomsClean runCausalWiden
#axiomsClean runCausalMask
#axiomsClean runCausalFill
#axiomsClean newRegular_causal_scores

end
end VeriTile.Triton.FP.BaddbmmMask
