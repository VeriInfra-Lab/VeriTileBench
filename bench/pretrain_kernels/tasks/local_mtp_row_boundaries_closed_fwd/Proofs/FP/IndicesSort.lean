import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.IndicesCut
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


def indicesPublish {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits indicesNames s flags 127) :
    {t : State α // run M (indicesCutTail n) s=some t} := by
  have hz := h.row
  have hc := h.count
  dsimp [indicesNames] at hz hc
  refine ⟨?_,?_⟩
  swap
  simp [indicesCutTail,indicesAfterRank,originalSortIndicesWidth,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  rfl

theorem indices_publish_safe {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits indicesNames s flags 127) (b : RegionName→Nat)
    (out : n≤b "vsort_index") : Safety.traceSafeList M b (indicesCutTail n) s := by
  have hz := h.row
  have hc := h.count
  dsimp [indicesNames] at hz hc
  simp [indicesCutTail,indicesAfterRank,originalSortIndicesWidth,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp.eq_def,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,State.setReg,
    numeric,numericEq,numericLt,natLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hc]
  intro i
  exact i.isLt.trans_le out

theorem indices_publish_cell {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits indicesNames s flags 127)  (j : Fin n) :
    (indicesPublish n fits M s flags h).val.mem "vsort_index" j.val=Cell.mk .int (Int.ofNat (index flags ⟨j.val,j.isLt.trans_le fits⟩)) := by
  simp only [indicesPublish]
  rw [dense_at n "vsort_index" _ _ j.val j.isLt]
  simp only [cutValues,indexPrefix_full]

theorem indices_publish_frame {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (h : CutReady n fits indicesNames s flags 127) (r : RegionName) (i : Nat)
    (outside : Or (r ≠ "vsort_index") (n ≤ i)) :
    (indicesPublish n fits M s flags h).val.mem r i=s.mem r i := by
  simp only [indicesPublish]
  exact dense_frame n "vsort_index" _ _ r i outside

attribute [local irreducible] indicesPublish

theorem sortIndices {α : Type} [Inhabited α] (n : Nat) (fits : n≤127) (M : Algebra α) (s : State α)
    (flags : Lane→Bool) (words : SortInput s flags) (b : RegionName→Nat)
    (read : 127≤b "vwhere") (writable : n≤b "vsort_index") :
    ∃ t, VeriTile.Triton.FP.StableTopKScratch.Trace M b (originalSortIndicesWidth n).surfaceBody s t ∧ Frames [("vsort_index",n)] s t ∧
      ∀ j : Fin n, t.mem "vsort_index" j.val=Cell.mk .int (Int.ofNat (index flags ⟨j.val,j.isLt.trans_le fits⟩)) := by
  obtain ⟨ranked,rankTrace,rankReady,rankMem⟩ := indices_ranks n M s flags words b read
  obtain ⟨mid,cutTrace,cutReady,cutMem⟩ := indices_cutoffs n fits M ranked flags rankReady b
  let t := indicesPublish n fits M mid flags cutReady
  have publish : VeriTile.Triton.FP.StableTopKScratch.Trace M b (indicesCutTail n) mid t.val :=
    ⟨t.property,indices_publish_safe n fits M mid flags cutReady b writable⟩
  refine ⟨t.val,?_,?_,indices_publish_cell n fits M mid flags cutReady⟩
  · rw [indices_rank_split,indices_cut_split]
    exact rankTrace.concat (cutTrace.concat publish)
  · intro reg i outside
    have traceFrame := indices_publish_frame n fits M mid flags cutReady reg i (outside ("vsort_index",n) (by simp))
    exact traceFrame.trans (congrFun (congrFun (cutMem.trans rankMem) reg) i)

#axiomsClean sortIndices

end
end VeriTile.Triton.FP.MTPBoundary
