import bench.bug_detection.tasks.moe_router_softmax_swap.Proofs.FP.RouteLoop

namespace VeriTile.Triton.FP.RouterSoftmaxSwap
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32 zero32 sum_row)
open VeriTile.Triton.FP.MoETopKRenorm
  (p32 Axes topValuesWith normalizedWeightWith normalizedWeight normalizeTop scaledProbability narrowProbability
   read_word scale32 epsilon32 probStage zerosWith matrixScatter matrixScatter_frame matrixScatter_at probability_mem_generic)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

private theorem scale_literal (rest : Algebra Carrier) :
    (model rest).literal p32 .real 2.826=value32 scale32 := by
  change (if (2.826:ℝ)=2.826 then value32 scale32 else _)=_
  rw [if_pos rfl]

private theorem epsilon_literal (rest : Algebra Carrier) :
    (model rest).literal p32 .real 0.00000000000000000001=value32 epsilon32 := by
  unfold model VeriTile.Triton.FP.MoETopKRenorm.profile
  simp only [if_neg (by norm_num : (0.00000000000000000001:ℝ)≠2.826),if_true]

private theorem uniform_top (rest : Algebra Carrier) (candidate : Bool)
    (s : State Carrier) (routed : Routed candidate s.mem 6) :
    topValuesWith (model rest) s.mem=(fun _=>value32 (uniformScore candidate)) := by
  funext i
  unfold topValuesWith
  rw [routed.score i.1 i.2.1.val i.2.1.isLt,read_word]
  rfl

private theorem sum_uniform (rest : Algebra Carrier) (candidate : Bool) (row : Fin 16) :
    (model rest).reduceSum p32 (shape:=[16,6]) 1 Bool.true (fun _=>value32 (uniformScore candidate))
      (row,0,PUnit.unit)=value32 ((List.finRange 6).foldl
        (fun acc _=>FP.add .ieeeValue acc (uniformScore candidate)) zero32) := rfl

theorem probability_word (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier)
    (routed : Routed candidate s.mem 6) (i : TileIndex [16,6]) :
    normalizedWeight (sigmoidRest rest) Bool.false s.mem i=value16 (uniformWeight candidate) := by
  unfold normalizedWeight normalizedWeightWith
  change narrowProbability (model rest) (scaledProbability (model rest)
    (normalizeTop (model rest) (topValuesWith (model rest) s.mem))) i=_
  rw [uniform_top rest candidate s routed]
  unfold narrowProbability scaledProbability normalizeTop
  rw [sum_uniform rest candidate i.1,scale_literal rest,epsilon_literal rest]
  rfl

attribute [local irreducible] matrixScatter in
private theorem read_probability_cell (s : State Carrier)
    (z : Values Carrier .bf16 [16,2048]) (p : Values Carrier .bf16 [16,6])
    (row : Fin 16) (slot : Fin 6) :
    (matrixScatter "out" (fun i=>Cell.mk .bf16 (z i))
      (matrixScatter "route_prob" (fun i=>Cell.mk .bf16 (p i)) s)).mem "route_prob" (row.val*6+slot.val)=
        Cell.mk .bf16 (p (row,slot,PUnit.unit)) := by
  have kept : ("route_prob":RegionName)≠"out" := by decide
  exact (matrixScatter_frame (fun i=>Cell.mk .bf16 (z i)) _ _ kept).trans
    (matrixScatter_at "route_prob" (fun i=>Cell.mk .bf16 (p i)) s row slot)

attribute [local irreducible] matrixScatter probStage in
theorem written_with_value (M : Algebra Carrier) (s : State Carrier) (axes : Axes s)
    (row : Fin 16) (slot : Fin 6) (w : Carrier)
    (exactWord : normalizedWeightWith M Bool.false s.mem (row,slot,PUnit.unit)=w) :
    (probStage M Bool.false s axes).val.mem "route_prob" (row.val*6+slot.val)=Cell.mk .bf16 w := by
  have mem := probability_mem_generic M Bool.false s axes
  have cell := congrArg (fun f : RegionName→Nat→Cell Carrier=>f "route_prob" (row.val*6+slot.val)) mem
  have located := read_probability_cell s (zerosWith M) (normalizedWeightWith M Bool.false s.mem) row slot
  exact cell.trans (located.trans (congrArg (Cell.mk .bf16) exactWord))

#axiomsClean probability_word
#axiomsClean written_with_value
end
end VeriTile.Triton.FP.RouterSoftmaxSwap
