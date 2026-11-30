import bench.pretrain_kernels.tasks.local_route.Proofs.FP.TotalSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
import bench.support.FP.PointwiseScratch

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def fusedTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vsum_1_ptr : RegionName := scratch.total
  triton {
    r4_z = tl.arange($(n))
    r4_lane = tl.arange($(6))
    r4_value = tl.sum(tl.load($(vgather_ptr) + ((r4_z[:, None] * $(6)) + r4_lane[None, :]), dtype=tl.float32), axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vsum_1_ptr) + r4_z, r4_value)
  }

theorem fusedTotal_source (d : Scratch) :
    (fusedTotal d).surfaceBody=(fusedTotalWidth 256 d).surfaceBody := rfl

end
end VeriTile.Triton.FP.RouterScratch
