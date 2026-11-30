import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardMaskCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardMaskValueCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardScaleCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardAddCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardWidenCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardMaskRun oldMlaForwardMaskValueRun oldMlaForwardScaleRun oldMlaForwardAddRun oldMlaForwardWidenRun

def oldMlaForwardCausalScorePrefix : List ComputeStmt :=
  oldMlaForwardMask.surfaceBody ++ (oldMlaForwardMaskValue.surfaceBody ++ (oldMlaForwardScoreDot.surfaceBody ++ (oldMlaForwardScale.surfaceBody ++ (oldMlaForwardAdd.surfaceBody ++ (oldMlaForwardWiden.surfaceBody)))))


theorem oldMlaForward_causal_mask_ready (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true)
      (oldMlaForwardMask.surfaceBody ++ oldMlaForwardMaskValue.surfaceBody) s t ∧
      ForwardInputs t ∧
      (∀ (batch : Fin 2) (q j : Fin 128),
        (t.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
          value16 (lowBF16 (Causal.masked q j))) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.true rest
  let bounds := valueBounds Bool.true
  let mask := oldMlaForwardMaskRun 16384 Bool.true rest s
  have maskTrace : Trace M bounds oldMlaForwardMask.surfaceBody s mask.val :=
    ⟨mask.property,oldMlaForwardMask_safe 16384 Bool.true rest s bounds (by decide +kernel)⟩
  let fill := oldMlaForwardMaskValueRun 32768 Bool.true rest mask.val
  have fillTrace : Trace M bounds oldMlaForwardMaskValue.surfaceBody mask.val fill.val :=
    ⟨fill.property,oldMlaForwardMaskValue_safe 32768 Bool.true rest mask.val bounds (by decide +kernel) (by decide +kernel)⟩
  have frame (r : RegionName) (i : Nat) (noMask : r ≠ "vtriu")
      (noFill : r ≠ "vmasked_fill") : fill.val.mem r i=s.mem r i :=
    (oldMlaForwardMaskValue_frame 32768 Bool.true rest mask.val r i (Or.inl noFill)).trans
      (oldMlaForwardMask_frame 16384 Bool.true rest s r i (Or.inl noMask))
  have passed : ForwardInputs fill.val := by
    constructor
    · intro i
      rw [frame "input0" i (by decide) (by decide)]
      exact inputs.query i
    · intro i
      rw [frame "input1" i (by decide) (by decide)]
      exact inputs.key i
    · intro i
      rw [frame "input2" i (by decide) (by decide)]
      exact inputs.value i
  refine ⟨fill.val,maskTrace.concat fillTrace,passed,?_,fun i=>frame "input2" i (by decide) (by decide)⟩
  intro batch q j
  have masked : (mask.val.mem "vtriu" (q.val*128+j.val)).read .bool=Causal.masked q j := by
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using
      read_cell (oldMlaForwardMask_causal_cell rest s 0 q j)
  exact read_cell (oldMlaForwardMaskValue_causal_cell rest mask.val batch q j masked)

theorem oldMlaForward_causal_after_mask (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s)
    (maskWords : ∀ (batch : Fin 2) (q j : Fin 128),
      (s.mem "vmasked_fill" (batch.val*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j))) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true)
      (oldMlaForwardScoreDot.surfaceBody ++ (oldMlaForwardScale.surfaceBody ++
        (oldMlaForwardAdd.surfaceBody ++ oldMlaForwardWiden.surfaceBody))) s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.true rest
  let bounds := valueBounds Bool.true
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
  let scale := oldMlaForwardScaleRun 131072 Bool.true rest dot
  have scaleTrace : Trace M bounds oldMlaForwardScale.surfaceBody dot scale.val :=
    ⟨scale.property,oldMlaForwardScale_safe 131072 Bool.true rest dot bounds (by decide +kernel) (by decide +kernel)⟩
  let add := oldMlaForwardAddRun 131072 M scale.val
  have addTrace : Trace M bounds oldMlaForwardAdd.surfaceBody scale.val add.val :=
    ⟨add.property,oldMlaForwardAdd_safe 131072 M scale.val bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  let wide := oldMlaForwardWidenRun 131072 Bool.true rest add.val
  have wideTrace : Trace M bounds oldMlaForwardWiden.surfaceBody add.val wide.val :=
    ⟨wide.property,oldMlaForwardWiden_safe 131072 Bool.true rest add.val bounds (by decide +kernel) (by decide +kernel)⟩
  have row (g : Fin 8) (q j : Fin 128) :
      (wide.val.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j) := by
    have a := read_cell (oldMlaForwardScale_causal_cell rest dot g q j (dotRead g q j))
    have b : (scale.val.mem "vmasked_fill" ((g.val/4)*16384+q.val*128+j.val)).read .bf16 =
        value16 (lowBF16 (Causal.masked q j)) := by
      let batch : Fin 2 := ⟨g.val/4,by have hg:=g.isLt; omega⟩
      rw [oldMlaForwardScale_frame 131072 Bool.true rest dot "vmasked_fill" _ (Or.inl (by decide)),
        dotFrame "vmasked_fill" _ (Or.inl (by decide))]
      exact maskWords batch q j
    have sum := read_cell (oldMlaForwardAdd_causal_cell rest scale.val g q j a b)
    exact read_cell (oldMlaForwardWiden_causal_cell rest add.val g q j sum)
  refine ⟨wide.val,dotTrace.concat (scaleTrace.concat (addTrace.concat wideTrace)),row,?_⟩
  intro i
  rw [oldMlaForwardWiden_frame 131072 Bool.true rest add.val "input2" i (Or.inl (by decide)),
    oldMlaForwardAdd_frame 131072 M scale.val "input2" i (Or.inl (by decide)),
    oldMlaForwardScale_frame 131072 Bool.true rest dot "input2" i (Or.inl (by decide)),
    dotFrame "input2" i (Or.inl (by decide))]

theorem oldMlaForward_causal_scores (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true) oldMlaForwardCausalScorePrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.false q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  obtain ⟨masked,hMask,inMask,maskWords,maskFrame⟩ := oldMlaForward_causal_mask_ready rest s inputs
  obtain ⟨t,hScore,words,scoreFrame⟩ := oldMlaForward_causal_after_mask rest masked inMask maskWords
  refine ⟨t,?_,words,fun i=>(scoreFrame i).trans (maskFrame i)⟩
  simpa only [oldMlaForwardCausalScorePrefix,List.append_assoc] using hMask.concat hScore

#axiomsClean oldMlaForward_causal_mask_ready
#axiomsClean oldMlaForward_causal_after_mask
#axiomsClean oldMlaForward_causal_scores
end
end VeriTile.Triton.FP.BaddbmmMask
