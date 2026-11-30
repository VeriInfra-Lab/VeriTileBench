import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreInputs
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularScoreCapacity
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardMaskCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardMaskValueCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardScaleCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardAddCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardWidenCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldForwardMaskRun oldForwardMaskValueRun oldForwardScaleRun oldForwardAddRun oldForwardWidenRun

def oldRegularCausalScorePrefix : List ComputeStmt :=
  oldForwardMask.surfaceBody ++ (oldForwardMaskValue.surfaceBody ++ (oldForwardScoreDot.surfaceBody ++ (oldForwardScale.surfaceBody ++ (oldForwardAdd.surfaceBody ++ (oldForwardWiden.surfaceBody)))))


theorem oldRegular_causal_mask_ready (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier) (inputs : RegularScoreInputs s) :
    ∃ t, Trace (profile Bool.false rest) bounds
      (oldForwardMask.surfaceBody ++ oldForwardMaskValue.surfaceBody) s t ∧
      RegularScoreInputs t ∧
      (∀ (batch : Fin 2) (q j : Fin 128),
        (t.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
          value16 (lowBF16 (Causal.masked q j))) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.false rest
  let mask := oldForwardMaskRun 16384 Bool.false rest s
  have maskTrace : Trace M bounds oldForwardMask.surfaceBody s mask.val :=
    ⟨mask.property,oldForwardMask_safe 16384 Bool.false rest s bounds cap.mask⟩
  let fill := oldForwardMaskValueRun 32768 Bool.false rest mask.val
  have fillTrace : Trace M bounds oldForwardMaskValue.surfaceBody mask.val fill.val :=
    ⟨fill.property,oldForwardMaskValue_safe 32768 Bool.false rest mask.val bounds cap.maskValue cap.mask⟩
  have frame (r : RegionName) (i : Nat) (noMask : r ≠ "vtriu")
      (noFill : r ≠ "vmasked_fill") : fill.val.mem r i=s.mem r i :=
    (oldForwardMaskValue_frame 32768 Bool.false rest mask.val r i (Or.inl noFill)).trans
      (oldForwardMask_frame 16384 Bool.false rest s r i (Or.inl noMask))
  have passed : RegularScoreInputs fill.val := by
    constructor
    · intro i
      rw [frame "input0" i (by decide) (by decide)]
      exact inputs.query i
    · intro i
      rw [frame "input1" i (by decide) (by decide)]
      exact inputs.key i
  refine ⟨fill.val,maskTrace.concat fillTrace,passed,?_,fun i=>frame "input2" i (by decide) (by decide)⟩
  intro batch q j
  have masked : (mask.val.mem "vtriu" (q.val*128+j.val)).read .bool=Causal.masked q j := by
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using
      read_cell (oldForwardMask_causal_cell rest s 0 q j)
  exact read_cell (oldForwardMaskValue_causal_cell rest mask.val batch q j masked)

private theorem runCausalScale (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (dotWordAt : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vbmm" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false))) :
    ∃ t, Trace (profile Bool.false rest) bounds (oldForwardScaleWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vmul" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
          value16 (scaledBF16 Bool.false Bool.false)) ∧
      (∀ (r : RegionName) i, r ≠ "vmul" → t.mem r i = s.mem r i) := by
  let next := oldForwardScaleRun n Bool.false rest s
  have safe := oldForwardScale_safe n Bool.false rest s bounds
    (widthFit.trans cap.scale) cap.dot
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldForwardScale_causal_cell_at n rest s g q j inside (dotWordAt g q j)),
    fun r i other => oldForwardScale_frame n Bool.false rest s r i (Or.inl other)⟩

private theorem runCausalAdd (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (scaled : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vmul" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (scaledBF16 Bool.false Bool.false))
    (mask : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vmasked_fill" (g.val / 16 * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.false rest) bounds (oldForwardAddWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vadd" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
          value16 (originalBF Bool.false (Causal.masked q j))) ∧
      (∀ (r : RegionName) i, r ≠ "vadd" → t.mem r i = s.mem r i) := by
  let next := oldForwardAddRun n (profile Bool.false rest) s
  have safe := oldForwardAdd_safe n (profile Bool.false rest) s bounds
    (widthFit.trans cap.added) cap.scale cap.maskValue
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldForwardAdd_causal_cell_at n rest s g q j inside (scaled g q j) (mask g q j)),
    fun r i other => oldForwardAdd_frame n (profile Bool.false rest) s r i (Or.inl other)⟩

private theorem runCausalWiden (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (n : Nat) (rest : Algebra Carrier) (s : State Carrier)
    (widthFit : n ≤ 524288)
    (summed : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vadd" (g.val * 16384 + q.val * 128 + j.val)).read .bf16 =
        value16 (originalBF Bool.false (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.false rest) bounds (oldForwardWidenWidth n).surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128),
        g.val * 16384 + q.val * 128 + j.val < n →
        (t.mem "vto_copy" (g.val * 16384 + q.val * 128 + j.val)).read .real =
          value32 (Causal.score Bool.false Bool.false q j)) ∧
      (∀ (r : RegionName) i, r ≠ "vto_copy" → t.mem r i = s.mem r i) := by
  let next := oldForwardWidenRun n Bool.false rest s
  have safe := oldForwardWiden_safe n Bool.false rest s bounds
    (widthFit.trans cap.widen) cap.added
  exact ⟨next.val, ⟨next.property, safe⟩,
    fun g q j inside => read_cell (oldForwardWiden_causal_cell_at n rest s g q j inside (summed g q j)),
    fun r i other => oldForwardWiden_frame n Bool.false rest s r i (Or.inl other)⟩

private theorem scoreAddress (g : Fin 32) (q j : Fin 128) :
    g.val * 16384 + q.val * 128 + j.val < 524288 := by
  have hg := g.isLt
  have hq := q.isLt
  have hj := j.isLt
  omega

theorem oldRegular_causal_scale_stage (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (q j : Fin 128),
      (s.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16=value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false))) :
    ∃ t, Trace (profile Bool.false rest) bounds oldForwardScale.surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (scaledBF16 Bool.false Bool.false)) ∧
      (∀ r i, r ≠ "vmul" → t.mem r i=s.mem r i) := by
  obtain ⟨t, ran, words, frame⟩ := runCausalScale bounds cap 524288 rest s (Nat.le_refl _) scores
  exact ⟨t, ran, (fun g q j => words g q j (scoreAddress g q j)),
    fun r i other => frame r i (fun eq => other (congrArg (fun n : RegionName => n.name) eq))⟩

theorem oldRegular_causal_add_stage (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (q j : Fin 128), (s.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 =
      value16 (scaledBF16 Bool.false Bool.false))
    (mask : ∀ (g : Fin 32) (q j : Fin 128), (s.mem "vmasked_fill" ((g.val/16)*16384+q.val*128+j.val)).read .bf16 =
      value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.false rest) bounds oldForwardAdd.surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vadd" (g.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (originalBF Bool.false (Causal.masked q j))) ∧
      (∀ r i, r ≠ "vadd" → t.mem r i=s.mem r i) := by
  obtain ⟨t, ran, words, frame⟩ := runCausalAdd bounds cap 524288 rest s (Nat.le_refl _) scores mask
  exact ⟨t, ran, (fun g q j => words g q j (scoreAddress g q j)),
    fun r i other => frame r i (fun eq => other (congrArg (fun n : RegionName => n.name) eq))⟩

theorem oldRegular_causal_widen_stage (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ (g : Fin 32) (q j : Fin 128), (s.mem "vadd" (g.val*16384+q.val*128+j.val)).read .bf16 =
      value16 (originalBF Bool.false (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.false rest) bounds oldForwardWiden.surfaceBody s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.false Bool.false q j)) ∧
      (∀ r i, r ≠ "vto_copy" → t.mem r i=s.mem r i) := by
  obtain ⟨t, ran, words, frame⟩ := runCausalWiden bounds cap 524288 rest s (Nat.le_refl _) scores
  exact ⟨t, ran, (fun g q j => words g q j (scoreAddress g q j)),
    fun r i other => frame r i (fun eq => other (congrArg (fun n : RegionName => n.name) eq))⟩

theorem oldRegular_causal_after_mask (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier) (inputs : RegularScoreInputs s)
    (maskWords : ∀ (batch : Fin 2) (q j : Fin 128),
      (s.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.false rest) bounds
      (oldForwardScoreDot.surfaceBody ++ (oldForwardScale.surfaceBody ++
        (oldForwardAdd.surfaceBody ++ oldForwardWiden.surfaceBody))) s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.false Bool.false q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.false rest
  obtain ⟨dot, dotTrace, dotFrame, dotCell⟩ :=
    oldForwardScoreDot_execution Bool.false rest s bounds
      cap.query cap.key cap.dot
  have dotRead (g : Fin 32) (q j : Fin 128) :
      (dot.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16=value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false)) := by
    let ij : TileIndex [128,128] := (q,j,PUnit.unit)
    have cell := (dotCell g.val g.isLt ij).trans
      (oldForwardScoreDot_word rest s g.val ij inputs.query inputs.key)
    have addr : dotOffset g.val ij=g.val*16384+q.val*128+j.val := by
      unfold ij dotOffset
      rfl
    rw [addr] at cell
    exact read_cell (d:=.bf16) cell
  obtain ⟨scaled,scaleTrace,scaleWord,scaleFrame⟩ := oldRegular_causal_scale_stage bounds cap rest dot dotRead
  have masked (g : Fin 32) (q j : Fin 128) :
      (scaled.mem "vmasked_fill" ((g.val/16)*16384+q.val*128+j.val)).read .bf16=value16 (lowBF16 (Causal.masked q j)) := by
    let batch : Fin 2 := ⟨g.val/16,by have hg:=g.isLt; omega⟩
    rw [scaleFrame "vmasked_fill" _ (by decide),dotFrame "vmasked_fill" _ (Or.inl (by decide))]
    exact maskWords batch q j
  obtain ⟨added,addTrace,addWord,addFrame⟩ := oldRegular_causal_add_stage bounds cap rest scaled scaleWord masked
  obtain ⟨widened,wideTrace,words,wideFrame⟩ := oldRegular_causal_widen_stage bounds cap rest added addWord
  refine ⟨widened,dotTrace.concat (scaleTrace.concat (addTrace.concat wideTrace)),words,?_⟩
  intro i
  rw [wideFrame "input2" i (by decide),addFrame "input2" i (by decide),
    scaleFrame "input2" i (by decide),dotFrame "input2" i (Or.inl (by decide))]


theorem oldRegular_causal_scores (bounds : RegionName → Nat) (cap : RegularScoreCapacity bounds) (rest : Algebra Carrier) (s : State Carrier) (inputs : RegularScoreInputs s) :
    ∃ t, Trace (profile Bool.false rest) bounds oldRegularCausalScorePrefix s t ∧
      (∀ (g : Fin 32) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.false Bool.false q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨masked,hMask,inMask,maskWords,maskFrame⟩ := oldRegular_causal_mask_ready bounds cap rest s inputs
  obtain ⟨t,hScore,words,scoreFrame⟩ := oldRegular_causal_after_mask bounds cap rest masked inMask maskWords
  refine ⟨t,?_,words,fun i=>(scoreFrame i).trans (maskFrame i)⟩
  simpa only [oldRegularCausalScorePrefix,List.append_assoc] using hMask.concat hScore

#axiomsClean oldRegular_causal_mask_ready
#axiomsClean oldRegular_causal_after_mask
#axiomsClean oldRegular_causal_scores
end
end VeriTile.Triton.FP.BaddbmmMask
