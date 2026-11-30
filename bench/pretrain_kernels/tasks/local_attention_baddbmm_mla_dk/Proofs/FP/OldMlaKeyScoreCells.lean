import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreState

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardScaleRun oldMlaForwardAddRun oldMlaForwardWidenRun

private theorem oldMlaForwardScale_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (inside : g.val*16384+q.val*128+j.val < n)
    (word0 : (s.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.true)))
    : (oldMlaForwardScaleRun n Bool.true rest s).val.mem "vmul" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (scaledBF16 Bool.true Bool.false)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val,inside⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+q.val*128+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := oldMlaForwardScale_cell n Bool.true rest s pos
  change (oldMlaForwardScaleRun n Bool.true rest s).val.mem "vmul" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_scale Bool.true rest))

private theorem oldMlaForwardWiden_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (inside : g.val*16384+q.val*128+j.val < n)
    (word0 : (s.mem "vadd" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (originalBF Bool.true (Causal.masked q j)))
    : (oldMlaForwardWidenRun n Bool.true rest s).val.mem "vto_copy" (g.val*16384+q.val*128+j.val) = Cell.mk .real (value32 (Causal.score Bool.true Bool.false q j)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val,inside⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+q.val*128+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := oldMlaForwardWiden_cell n Bool.true rest s pos
  change (oldMlaForwardWidenRun n Bool.true rest s).val.mem "vto_copy" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  have words := masked_score Bool.true rest (if q.val<j.val then 1 else 0)
  by_cases blocked : q.val<j.val
  · apply cell.trans
    simpa [Causal.score,Causal.masked,blocked,scoreAt] using congrArg (Cell.mk .real) words
  · apply cell.trans
    simpa [Causal.score,Causal.masked,blocked,scoreAt] using congrArg (Cell.mk .real) words

private theorem runCausalScale (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 131072)
    (dotWordAt : ∀ (g : Fin 8) (q j : Fin 128),
      (s.mem "vbmm" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.true))) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaForwardScaleWidth n).surfaceBody s t ∧
      (∀ (g : Fin 8) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vmul" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
          value16 (scaledBF16 Bool.true Bool.false)) ∧
      (∀ (r : RegionName) i, r ≠ "vmul" → t.mem r i = s.mem r i) := by
  let next := oldMlaForwardScaleRun n Bool.true rest s
  have safe := oldMlaForwardScale_safe n Bool.true rest s keyBounds
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldMlaForwardScale_causal_cell_at n rest s g q j inside (dotWordAt g q j)),
    fun r i other => oldMlaForwardScale_frame n Bool.true rest s r i (Or.inl other)⟩

private theorem runCausalAdd (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 131072)
    (scaled : ∀ (g : Fin 8) (q j : Fin 128),
      (s.mem "vmul" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (scaledBF16 Bool.true Bool.false))
    (mask : ∀ (g : Fin 8) (q j : Fin 128),
      (s.mem "vmasked_fill" (g.val / 4 * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaForwardAddWidth n).surfaceBody s t ∧
      (∀ (g : Fin 8) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vadd" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
          value16 (originalBF Bool.true (Causal.masked q j))) ∧
      (∀ (r : RegionName) i, r ≠ "vadd" → t.mem r i = s.mem r i) := by
  let next := oldMlaForwardAddRun n (profile Bool.true rest) s
  have safe := oldMlaForwardAdd_safe n (profile Bool.true rest) s keyBounds
    (widthFit.trans (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldMlaForwardAdd_causal_cell_at n rest s g q j inside (scaled g q j) (mask g q j)),
    fun r i other => oldMlaForwardAdd_frame n (profile Bool.true rest) s r i (Or.inl other)⟩

private theorem runCausalWiden (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 131072)
    (summed : ∀ (g : Fin 8) (q j : Fin 128),
      (s.mem "vadd" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (originalBF Bool.true (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaForwardWidenWidth n).surfaceBody s t ∧
      (∀ (g : Fin 8) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
          value32 (Causal.score Bool.true Bool.false q j)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy" → t.mem r i = s.mem r i) := by
  let next := oldMlaForwardWidenRun n Bool.true rest s
  have safe := oldMlaForwardWiden_safe n Bool.true rest s keyBounds
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldMlaForwardWiden_causal_cell_at n rest s g q j inside (summed g q j)),
    fun r i other => oldMlaForwardWiden_frame n Bool.true rest s r i (Or.inl other)⟩

private theorem scoreAddress (g : Fin 8) (q j : Fin 128) :
    g.val * 16384 + q.val * 128 + j.val < 131072 := by
  have hg := g.isLt
  have hq := q.isLt
  have hj := j.isLt
  omega

theorem oldMlaKey_causal_after_dot (rest : Algebra Carrier) (dot : State Carrier)
    (dotRead : ∀ (g : Fin 8) (q j : Fin 128),
      (dot.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.true)))
    (maskWords : ∀ (batch : Fin 2) (q j : Fin 128),
      (dot.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.true rest) keyBounds
      (oldMlaForwardScale.surfaceBody ++
        (oldMlaForwardAdd.surfaceBody ++ oldMlaForwardWiden.surfaceBody)) dot t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j)) ∧
      KeyInputFrame dot t := by
  obtain ⟨scaled, a, values, fa⟩ :=
    runCausalScale 131072 rest dot (Nat.le_refl _) dotRead
  have masks (g : Fin 8) (q j : Fin 128) :
      (scaled.mem "vmasked_fill" (g.val / 4 * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j)) := by
    let batch : Fin 2 := ⟨g.val / 4, by have hg := g.isLt; omega⟩
    rw [fa "vmasked_fill" _ (by decide)]
    exact maskWords batch q j
  obtain ⟨added, c, sums, fc⟩ := runCausalAdd 131072 rest scaled (Nat.le_refl _)
    (fun g q j => values g q j (scoreAddress g q j)) masks
  obtain ⟨t, d, words, fd⟩ := runCausalWiden 131072 rest added (Nat.le_refl _)
    (fun g q j => sums g q j (scoreAddress g q j))
  refine ⟨t, a.concat (c.concat d), (fun g q j => words g q j (scoreAddress g q j)), ?_⟩
  intro r input i
  exact (fd r i (key_input_ne input (by decide))).trans
    ((fc r i (key_input_ne input (by decide))).trans (fa r i (key_input_ne input (by decide))))

#axiomsClean runCausalScale
#axiomsClean runCausalAdd
#axiomsClean runCausalWiden
#axiomsClean oldMlaKey_causal_after_dot
end
end VeriTile.Triton.FP.BaddbmmMask
