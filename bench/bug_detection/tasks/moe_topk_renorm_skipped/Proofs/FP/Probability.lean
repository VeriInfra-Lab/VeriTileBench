import bench.bug_detection.tasks.moe_topk_renorm_skipped.Proofs.FP.ProbabilityWords

namespace VeriTile.Triton.FP.MoETopKRenorm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

attribute [local irreducible] probStage matrixScatter normalizedWeight zerosTile profile weight16
  List.finRange TileShape.allIndices

private theorem weight_readback (s : State Carrier) (actual : RegionName → Nat → Cell Carrier)
    (weights : TileIndex [16,6] → Cell Carrier) (zeros : TileIndex [16,2048] → Cell Carrier)
    (writes : actual = (matrixScatter "out" zeros (matrixScatter "route_prob" weights s)).mem)
    (row : Fin 16) (slot : Fin 6) :
    actual "route_prob" (row.val * 6 + slot.val) = weights (row, slot, PUnit.unit) := by
  let offset := row.val * 6 + slot.val
  calc
    _ = (matrixScatter "out" zeros (matrixScatter "route_prob" weights s)).mem "route_prob" offset :=
      congrArg (fun mem => mem "route_prob" offset) writes
    _ = (matrixScatter "route_prob" weights s).mem "route_prob" offset :=
      matrixScatter_frame zeros _ offset (by decide)
    _ = _ := matrixScatter_at "route_prob" weights s row slot

theorem probability_written (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier) (ready : Axes s)
    (routed : Routed s.mem 6) (row : Fin 16) (slot : Fin 6) :
    (probStage (profile rest) candidate s ready).val.mem "route_prob" (row.val * 6 + slot.val) =
      Cell.mk .bf16 (value16 (weight16 candidate)) := by
  let weights : TileIndex [16,6] → Cell Carrier :=
    fun i => Cell.mk .bf16 (normalizedWeight rest candidate s.mem i)
  let zeros : TileIndex [16,2048] → Cell Carrier := fun i => Cell.mk .bf16 (zerosTile rest i)
  have atWeight := weight_readback s (probStage (profile rest) candidate s ready).val.mem weights zeros
    (probability_memory rest candidate s ready) row slot
  exact atWeight.trans (congrArg (Cell.mk .bf16)
    (probability_word rest candidate s routed (row, slot, PUnit.unit)))

private theorem zero_readback (s : State Carrier) (actual : RegionName → Nat → Cell Carrier)
    (weights : TileIndex [16,6] → Cell Carrier) (zeros : TileIndex [16,2048] → Cell Carrier)
    (writes : actual = (matrixScatter "out" zeros (matrixScatter "route_prob" weights s)).mem)
    (row : Fin 16) (i : Fin 2048) :
    actual "out" (row.val * 2048 + i.val) = zeros (row, i, PUnit.unit) :=
  (congrArg (fun mem => mem "out" (row.val * 2048 + i.val)) writes).trans
    (matrixScatter_at "out" zeros (matrixScatter "route_prob" weights s) row i)

theorem zero_written (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier) (ready : Axes s)
    (row : Fin 16) (i : Fin 2048) :
    (probStage (profile rest) candidate s ready).val.mem "out" (row.val * 2048 + i.val) =
      Cell.mk .bf16 (value16 zero16) := by
  let weights : TileIndex [16,6] → Cell Carrier :=
    fun j => Cell.mk .bf16 (normalizedWeight rest candidate s.mem j)
  let zeros : TileIndex [16,2048] → Cell Carrier := fun j => Cell.mk .bf16 (zerosTile rest j)
  have atZero := zero_readback s (probStage (profile rest) candidate s ready).val.mem weights zeros
    (probability_memory rest candidate s ready) row i
  exact atZero.trans (congrArg (Cell.mk .bf16) (zero_tile rest (row, i, PUnit.unit)))

#axiomsClean probability_written
#axiomsClean zero_written
end
end VeriTile.Triton.FP.MoETopKRenorm
