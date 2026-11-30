import bench.bug_detection.tasks.attn_future_leak.Proofs.FP.ProbabilityValues
import bench.bug_detection.tasks.attn_future_leak.Proofs.FP.FullSafety
namespace VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
abbrev Carrier := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.Carrier
abbrev value16 := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value16
abbrev value32 := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.value32
abbrev model := VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.model
abbrev dot_supported := @VeriTile.Bench.BugDetection.attn_future_leak.SourceGraph.dot_supported
end
end VeriTile.Bench.BugDetection.attn_dropout_at_eval.SourceGraph
