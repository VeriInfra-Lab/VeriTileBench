import bench.examples.FusedLayerNorm.FPEquiv
import bench.examples.FusedLayerNorm.Proofs.LegacyFPEquiv
import bench.examples.FusedLayerNorm.Proofs.BoundedExactSingle

/-! The older model-specific proof is preserved above. No public rounded-real
equivalence or inequivalence is claimed here. BoundedExactSingle proves the
conditional nearestExactSingle result for 0 < N < 2^64. See OPEN.md for the
remaining obligations. -/
