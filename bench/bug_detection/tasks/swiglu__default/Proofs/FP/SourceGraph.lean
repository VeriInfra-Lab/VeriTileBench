import bench.bug_detection.tasks.ben_packed_fc1.Proofs.FP.SourceGraph

namespace VeriTile.Bench.BugDetection.swiglu__default.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
abbrev source := VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.source
abbrev io := VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.io
abbrev model {α : Type} (M : Algebra α) := VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.model M
open scoped VeriTile.Spec
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.pipeline M Bool.false allowed domain ≡[R]
      VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.pipeline M Bool.true allowed domain := by
  exact VeriTile.Bench.BugDetection.ben_packed_fc1.SourceGraph.equivalent M allowed domain R
#axiomsClean equivalent
end
end VeriTile.Bench.BugDetection.swiglu__default.SourceGraph
