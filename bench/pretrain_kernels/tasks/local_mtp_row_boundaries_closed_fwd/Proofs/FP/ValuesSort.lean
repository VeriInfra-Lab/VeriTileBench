import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.ValuesCut
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Address

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Frames)
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 7200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices


def valuesPublish {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits valuesNames s flags 127) :
    {t : State α // run M (valuesCutTail n) s=some t} := by
  have hz := h.row
  have hc := h.count
  dsimp [valuesNames] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [valuesCutTail,valuesAfterRank,originalSortValuesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem values_publish_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits valuesNames s flags 127) (b : RegionName→Nat)
    (read : 127≤b "vwhere") (out : n≤b "vsort_value") : Safety.traceSafeList M b (valuesCutTail n) s := by
  have hz := h.row
  have hc := h.count
  dsimp [valuesNames] at hz hc
  simp [valuesCutTail,valuesAfterRank,originalSortValuesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  constructor
  · intro i _
    let lane : Lane := ⟨i.val, i.isLt.trans_le fits⟩
    change (integralMod (α := α) .int (Int.ofNat (index flags lane)) 4294967296).toNat < _
    change (integralMod (α := Unit) .int (Int.ofNat (index flags lane)) 4294967296).toNat < _
    rw [index_uint32]
    exact (index_bound flags lane).trans_le read
  · intro i
    exact i.isLt.trans_le out

theorem values_publish_cell {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits valuesNames s flags 127) (words : SortInput s flags) (j : Fin n) :
    (valuesPublish n fits M s flags h).val.mem "vsort_value" j.val=Cell.mk .int (Int.ofNat (marker flags ⟨index flags ⟨j.val,j.isLt.trans_le fits⟩,index_bound _ _⟩)) := by
  simp only [valuesPublish]
  rw [dense_at n "vsort_value" _ _ j.val j.isLt]
  have data := words ⟨index flags ⟨j.val,j.isLt.trans_le fits⟩,index_bound _ _⟩
  simp only [cutValues, indexPrefix_full, Fin.val_mk]
  have address : (integralMod (α := α) .int (Int.ofNat (index flags
      ⟨j.val, j.isLt.trans_le fits⟩)) 4294967296).toNat =
      index flags ⟨j.val, j.isLt.trans_le fits⟩ :=
    index_uint32 flags ⟨j.val, j.isLt.trans_le fits⟩
  rw [address, data]

theorem values_publish_frame {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits valuesNames s flags 127) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vsort_value") (n ≤ i)) :
    (valuesPublish n fits M s flags h).val.mem r i=s.mem r i := by
  simp only [valuesPublish]
  exact dense_frame n "vsort_value" _ _ r i outside

attribute [local irreducible] valuesPublish

theorem sortValues {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) (b : RegionName→Nat)
    (read : 127≤b "vwhere") (writable : n≤b "vsort_value") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (originalSortValuesWidth n).surfaceBody s t ∧ Frames [("vsort_value",n)] s t ∧
      ∀ j : Fin n, t.mem "vsort_value" j.val=Cell.mk .int (Int.ofNat (marker flags ⟨index flags ⟨j.val,j.isLt.trans_le fits⟩,index_bound _ _⟩)) := by
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := values_ranks n M s flags words b read
  obtain ⟨mid,cutTrace,cutReady,cutMem⟩ := values_cutoffs n fits M ranked flags rankReady b
  have preserved : SortInput mid flags := by
    unfold SortInput
    rw [cutMem,rankMem]
    exact words
  let t := valuesPublish n fits M mid flags cutReady
  have publish : VeriTile.Triton.FP.StableTopKScratch.Trace M b (valuesCutTail n) mid t.val :=
    ⟨t.property,values_publish_safe n fits M mid flags cutReady b read writable⟩
  refine ⟨t.val,?_,?_,values_publish_cell n fits M mid flags cutReady preserved⟩
  · rw [values_rank_split,values_cut_split]
    exact rankTrace.concat (cutTrace.concat publish)
  · intro reg i outside
    have traceFrame := values_publish_frame n fits M mid flags cutReady reg i (outside ("vsort_value",n) (by simp))
    exact traceFrame.trans (congrFun (congrFun (cutMem.trans rankMem) reg) i)

#axiomsClean sortValues

end
end VeriTile.Triton.FP.MTPBoundary
