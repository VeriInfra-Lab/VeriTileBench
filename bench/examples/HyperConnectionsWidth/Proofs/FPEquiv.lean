import bench.examples.HyperConnectionsWidth.Proofs.RoundedScalar
import bench.examples.HyperConnectionsWidth.Proofs.RoundedMatrixSites

namespace VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP
open VeriTile Triton FP.Structural RoundedExt
open scoped VeriTile.Spec
noncomputable section

specification equivalence (tau : ℝ) (R : Rules) : original tau ≡[R] candidate tau :=
  complete_scalar tau R

#axiomsClean equivalence
end
end VeriTile.Bench.Examples.HyperConnectionsWidth.RoundedFP
