import bench.bug_detection.tasks.attn_gqa_tile_repeat.Proofs.FP.GenericReadback
namespace VeriTile.Bench.BugDetection.attn_gqa_tile_repeat.SourceGraph.Generic
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem probabilities_from_causal (rest : Algebra Carrier) (dot : DotOracle) (supported : DotSupport rest dot)
    (candidate : Bool) (mem referenceMem : RegionName → Nat → Cell Carrier) (seq depth head : Nat)
    (queries : qValues mem seq depth head = VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.qValues referenceMem seq depth 0)
    (keys : kValues mem seq depth (keyHead candidate head) = VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.kValues referenceMem seq depth 0) :
    probabilities rest dot supported candidate mem seq depth head =
      VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.probabilities rest dot supported Bool.false referenceMem seq depth 0 := by
  funext i
  simp only [probabilities,scores,dotValues,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.probabilities,
    VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.scores,VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Generic.dotValues,
    queries,keys,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  rfl
#axiomsClean probabilities_from_causal
end
end VeriTile.Bench.BugDetection.attn_gqa_tile_repeat.SourceGraph.Generic
