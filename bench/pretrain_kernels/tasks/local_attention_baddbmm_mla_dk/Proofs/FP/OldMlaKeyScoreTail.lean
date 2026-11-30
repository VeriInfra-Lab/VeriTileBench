import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreCells

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldMlaKey_causal_after_mask (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s)
    (maskWords : ∀ (batch : Fin 2) (q j : Fin 128),
      (s.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.true rest) (keyBounds)
      (oldMlaForwardScoreDot.surfaceBody ++ (oldMlaForwardScale.surfaceBody ++
        (oldMlaForwardAdd.surfaceBody ++ oldMlaForwardWiden.surfaceBody))) s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j)) ∧
      KeyInputFrame s t := by
  let M := profile Bool.true rest
  let bounds := keyBounds
  obtain ⟨dot, dotTrace, dotFrame, dotCell⟩ :=
    oldMlaForwardScoreDot_execution Bool.true rest s bounds
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have dotRead (g : Fin 8) (q j : Fin 128) :
      (dot.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16=value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.true)) := by
    let ij : TileIndex [128,128] := (q,j,PUnit.unit)
    have cell := (dotCell g.val g.isLt ij).trans
      (oldMlaForwardScoreDot_word rest s g.val ij inputs.query inputs.key)
    have addr : dotOffset g.val ij=g.val*16384+q.val*128+j.val := by
      unfold ij dotOffset
      rfl
    rw [addr] at cell
    exact read_cell (d:=.bf16) cell
  have existingMask (batch : Fin 2) (q j : Fin 128) :
      (dot.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j)) := by
    rw [dotFrame "vmasked_fill" _ (Or.inl (by decide))]
    exact maskWords batch q j
  obtain ⟨t,scores,words,afterFrame⟩ := oldMlaKey_causal_after_dot rest dot dotRead existingMask
  have priorFrame : KeyInputFrame s dot := by
    intro r input i
    exact dotFrame r i (Or.inl (key_input_ne input (by decide)))
  exact ⟨t,dotTrace.concat scores,words,priorFrame.trans afterFrame⟩

#axiomsClean oldMlaKey_causal_after_mask
end
end VeriTile.Triton.FP.BaddbmmMask
