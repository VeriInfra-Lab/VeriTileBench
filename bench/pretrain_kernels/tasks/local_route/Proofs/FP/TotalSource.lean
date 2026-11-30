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

def plainTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vsum_1_ptr : RegionName := scratch.total
  triton {
    r7_z = tl.arange($(n))
    r7_lane = tl.arange($(6))
    r7_value = tl.sum(tl.load($(vgather_ptr) + ((r7_z[:, None] * $(6)) + r7_lane[None, :]), dtype=tl.float32), axis=1)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vsum_1_ptr) + r7_z, r7_value)
  }

theorem plainTotal_source (d : Scratch) :
    (plainTotal d).surfaceBody=(plainTotalWidth 256 d).surfaceBody := rfl
def biasedTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_1_ptr : RegionName := scratch.gathered
  let vsum_1_ptr : RegionName := scratch.total
  triton {
    r8_z = tl.arange($(n))
    r8_lane = tl.arange($(6))
    r8_value = tl.sum(tl.load($(vgather_1_ptr) + ((r8_z[:, None] * $(6)) + r8_lane[None, :]), dtype=tl.float32), axis=1)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vsum_1_ptr) + r8_z, r8_value)
  }

theorem biasedTotal_source (d : Scratch) :
    (biasedTotal d).surfaceBody=(biasedTotalWidth 256 d).surfaceBody := rfl

def totalIndex (row lane : Nat) : Nat := row*6+lane

theorem total_bound {n : Nat} (rows : n≤256) (row : Fin n) (lane : Fin 6) :
    totalIndex row.val lane.val<1536 := by
  have hr:=row.isLt
  have hl:=lane.isLt
  unfold totalIndex
  omega
end
end VeriTile.Triton.FP.RouterScratch
