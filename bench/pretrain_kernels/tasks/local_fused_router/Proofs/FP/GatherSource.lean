import bench.pretrain_kernels.tasks.local_route.Proofs.FP.GatherSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def fusedGatheredWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vgather_ptr : RegionName := scratch.gathered
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(vsigmoid_ptr) + ((((r3_z / $(6)) % $(256)) * $(128)) + (tl.load($(vsort_index_ptr) + ((((r3_z / $(6)) % $(256)) * $(128)) + (r3_z % $(6))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vgather_ptr) + r3_z, r3_value)
  }

theorem fusedGathered_source (d : Scratch) :
    (fusedGathered d).surfaceBody=(fusedGatheredWidth 1536 d).surfaceBody := rfl

end
end VeriTile.Triton.FP.RouterScratch
