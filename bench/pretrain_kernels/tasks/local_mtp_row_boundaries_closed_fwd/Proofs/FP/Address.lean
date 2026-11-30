import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Range
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase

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


theorem index_uint32 (flags : Lane→Bool) (i : Lane) :
    (integralMod (α := Unit) .int (Int.ofNat (index flags i)) 4294967296).toNat=index flags i := by
  have small := index_bound flags i
  have nonneg : (0 : Int) ≤ Int.ofNat (index flags i) := Int.ofNat_nonneg _
  have fits : Int.ofNat (index flags i)<4294967296 :=
    (Int.ofNat_lt.mpr small).trans (by decide : (127 : Int)<4294967296)
  change (Int.ofNat (index flags i) % 4294967296).toNat=index flags i
  rw [Int.emod_eq_of_lt nonneg fits]
  rfl

#axiomsClean index_uint32

end
end VeriTile.Triton.FP.MTPBoundary
