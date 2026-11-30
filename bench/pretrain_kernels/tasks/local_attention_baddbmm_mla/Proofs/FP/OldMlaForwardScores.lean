import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardMaskRow
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardMaskValueRow
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardScaleRow
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardAddRow
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardWidenRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardMaskRun oldMlaForwardMaskValueRun oldMlaForwardScaleRun oldMlaForwardAddRun oldMlaForwardWidenRun

def oldMlaForwardScorePrefix : List ComputeStmt :=
  oldMlaForwardMask.surfaceBody ++ (oldMlaForwardMaskValue.surfaceBody ++ (oldMlaForwardScoreDot.surfaceBody ++ (oldMlaForwardScale.surfaceBody ++ (oldMlaForwardAdd.surfaceBody ++ (oldMlaForwardWiden.surfaceBody)))))


theorem oldMlaForward_scores (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (forwardBounds Bool.true) oldMlaForwardScorePrefix s t ∧
      (∀ (g : Fin 8) (j : Fin 128), (t.mem "vto_copy" (g.val*16384+j.val)).read .real =
        value32 (scoreAt Bool.true Bool.false j.val)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.true rest
  let bounds := forwardBounds Bool.true
  let mask := oldMlaForwardMaskRun 16384 Bool.true rest s
  have maskTrace : Trace M bounds oldMlaForwardMask.surfaceBody s mask.val :=
    ⟨mask.property,oldMlaForwardMask_safe 16384 Bool.true rest s bounds (by decide +kernel)⟩
  let fill := oldMlaForwardMaskValueRun 32768 Bool.true rest mask.val
  have fillTrace : Trace M bounds oldMlaForwardMaskValue.surfaceBody mask.val fill.val :=
    ⟨fill.property,oldMlaForwardMaskValue_safe 32768 Bool.true rest mask.val bounds (by decide +kernel) (by decide +kernel)⟩
  obtain ⟨dot, dotTrace, dotFrame, dotCell⟩ :=
    oldMlaForwardScoreDot_execution Bool.true rest fill.val bounds
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have qWord (i : Nat) : (fill.val.mem "input0" i).read .bf16=value16 qUniform := by
    rw [oldMlaForwardMaskValue_frame 32768 Bool.true rest mask.val "input0" i (Or.inl (by decide)),
      oldMlaForwardMask_frame 16384 Bool.true rest s "input0" i (Or.inl (by decide))]
    exact inputs.query i
  have kWord (i : Nat) : (fill.val.mem "input1" i).read .bf16=value16 kUniform := by
    rw [oldMlaForwardMaskValue_frame 32768 Bool.true rest mask.val "input1" i (Or.inl (by decide)),
      oldMlaForwardMask_frame 16384 Bool.true rest s "input1" i (Or.inl (by decide))]
    exact inputs.key i
  have dotRead (g : Fin 8) (j : Fin 128) :
      (dot.mem "vbmm" (g.val*16384+j.val)).read .bf16=value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.true)) := by
    let ij : TileIndex [128,128] := (0,j,PUnit.unit)
    have cell := (dotCell g.val g.isLt ij).trans
      (oldMlaForwardScoreDot_word rest fill.val g.val ij qWord kWord)
    have addr : dotOffset g.val ij=g.val*16384+j.val := by
      unfold ij dotOffset
      simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero]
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
  have row (g : Fin 8) (j : Fin 128) :
      (wide.val.mem "vto_copy" (g.val*16384+j.val)).read .real =
        value32 (scoreAt Bool.true Bool.false j.val) := by
    have a := read_cell (oldMlaForwardScale_row rest dot g j (dotRead g j))
    have b : (scale.val.mem "vmasked_fill" ((g.val/4)*16384+j.val)).read .bf16 =
        value16 (lowBF16 (decide (j.val≠0))) := by
      let batch : Fin 2 := ⟨g.val/4,by have hg:=g.isLt; omega⟩
      rw [oldMlaForwardScale_frame 131072 Bool.true rest dot "vmasked_fill" _ (Or.inl (by decide)),
        dotFrame "vmasked_fill" _ (Or.inl (by decide))]
      have masked : (mask.val.mem "vtriu" j.val).read .bool=decide (j.val≠0) := by
        simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using
          read_cell (oldMlaForwardMask_row rest s 0 j)
      exact read_cell (oldMlaForwardMaskValue_row rest mask.val batch j masked)
    have sum := read_cell (oldMlaForwardAdd_row rest scale.val g j a b)
    exact read_cell (oldMlaForwardWiden_row rest add.val g j sum)
  refine ⟨wide.val,maskTrace.concat (fillTrace.concat (dotTrace.concat
    (scaleTrace.concat (addTrace.concat wideTrace)))),row,?_⟩
  intro i
  rw [oldMlaForwardWiden_frame 131072 Bool.true rest add.val "input2" i (Or.inl (by decide)),
    oldMlaForwardAdd_frame 131072 M scale.val "input2" i (Or.inl (by decide)),
    oldMlaForwardScale_frame 131072 Bool.true rest dot "input2" i (Or.inl (by decide)),
    dotFrame "input2" i (Or.inl (by decide)),
    oldMlaForwardMaskValue_frame 32768 Bool.true rest mask.val "input2" i (Or.inl (by decide)),
    oldMlaForwardMask_frame 16384 Bool.true rest s "input2" i (Or.inl (by decide))]

#axiomsClean oldMlaForward_scores

end
end VeriTile.Triton.FP.BaddbmmMask
