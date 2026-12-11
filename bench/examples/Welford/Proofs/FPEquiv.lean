import bench.examples.Welford.FPEquiv
import bench.examples.Welford.Proofs.LegacyFPEquiv
import bench.examples.Welford.Proofs.BoundedExactSingle

/-! The older model-specific proof is preserved above. No public rounded-real
equivalence or inequivalence is claimed here. BoundedExactSingle proves the
conditional nearestExactSingle result for 0 < N < 2^64. See OPEN.md for the
remaining obligations. -/
