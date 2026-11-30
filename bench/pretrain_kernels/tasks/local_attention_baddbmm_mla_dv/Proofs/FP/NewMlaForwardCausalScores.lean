import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.ValueBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardScoreDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardWidenCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardMaskCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.NewMlaForwardFillCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody newMlaForwardWidenRun newMlaForwardMaskRun newMlaForwardFillRun

def newMlaForwardCausalScorePrefix : List ComputeStmt :=
  newMlaForwardScoreDot.surfaceBody ++ (newMlaForwardWiden.surfaceBody ++ (newMlaForwardMask.surfaceBody ++ (newMlaForwardFill.surfaceBody)))


theorem newMlaForward_causal_scores (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true) newMlaForwardCausalScorePrefix s t ∧
      (∀ (g : Fin 8) (q j : Fin 128), (t.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.true q j)) ∧
      (∀ i, t.mem "input2" i=s.mem "input2" i) := by
  let M := profile Bool.true rest
  let bounds := valueBounds Bool.true
  obtain ⟨dot, dotTrace, dotFrame, dotCell⟩ :=
    newMlaForwardScoreDot_execution Bool.true rest s bounds
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have qWord (i : Nat) : (s.mem "input0" i).read .bf16=value16 qUniform := by
    exact inputs.query i
  have kWord (i : Nat) : (s.mem "input1" i).read .bf16=value16 kUniform := by
    exact inputs.key i
  have dotRead (g : Fin 8) (q j : Fin 128) :
      (dot.mem "candidate_vbaddbmm" (g.val*16384+q.val*128+j.val)).read .bf16=value16 (scaledBF16 Bool.true Bool.true) := by
    let ij : TileIndex [128,128] := (q,j,PUnit.unit)
    have cell := (dotCell g.val g.isLt ij).trans
      (newMlaForwardScoreDot_word rest s g.val ij qWord kWord)
    have addr : dotOffset g.val ij=g.val*16384+q.val*128+j.val := by
      unfold ij dotOffset
      rfl
    rw [addr] at cell
    exact read_cell (d:=.bf16) cell
  let wide := newMlaForwardWidenRun 131072 Bool.true rest dot
  have wideTrace : Trace M bounds newMlaForwardWiden.surfaceBody dot wide.val :=
    ⟨wide.property,newMlaForwardWiden_safe 131072 Bool.true rest dot bounds (by decide +kernel) (by decide +kernel)⟩
  let mask := newMlaForwardMaskRun 16384 Bool.true rest wide.val
  have maskTrace : Trace M bounds newMlaForwardMask.surfaceBody wide.val mask.val :=
    ⟨mask.property,newMlaForwardMask_safe 16384 Bool.true rest wide.val bounds (by decide +kernel)⟩
  let fill := newMlaForwardFillRun 131072 Bool.true rest mask.val
  have fillTrace : Trace M bounds newMlaForwardFill.surfaceBody mask.val fill.val :=
    ⟨fill.property,newMlaForwardFill_safe 131072 Bool.true rest mask.val bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have row (g : Fin 8) (q j : Fin 128) :
      (fill.val.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (Causal.score Bool.true Bool.true q j) := by
    have maskWord : (mask.val.mem "candidate_vtriu" (q.val*128+j.val)).read .bool=Causal.masked q j := by
      simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using
        read_cell (newMlaForwardMask_causal_cell rest wide.val 0 q j)
    have col : (mask.val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
        value32 (scoreWord Bool.true Bool.true) := by
      rw [newMlaForwardMask_frame 16384 Bool.true rest wide.val "candidate_vto_copy" _ (Or.inl (by decide))]
      exact read_cell (newMlaForwardWiden_causal_cell rest dot g q j (dotRead g q j))
    exact read_cell (newMlaForwardFill_causal_cell rest mask.val g q j maskWord col)
  refine ⟨fill.val,dotTrace.concat (wideTrace.concat (maskTrace.concat fillTrace)),row,?_⟩
  intro i
  rw [newMlaForwardFill_frame 131072 Bool.true rest mask.val "input2" i (Or.inl (by decide)),
    newMlaForwardMask_frame 16384 Bool.true rest wide.val "input2" i (Or.inl (by decide)),
    newMlaForwardWiden_frame 131072 Bool.true rest dot "input2" i (Or.inl (by decide))]
  exact dotFrame "input2" i (Or.inl (by decide))

#axiomsClean newMlaForward_causal_scores

end
end VeriTile.Triton.FP.BaddbmmMask
