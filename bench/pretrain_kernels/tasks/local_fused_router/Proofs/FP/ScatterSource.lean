import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScatterSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxHeartbeats 5400000

def fusedScatterWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vmul_1_ptr : RegionName := scratch.weighted
  let vscatter_ptr : RegionName := scratch.scattered
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.broadcast_to(0.0, [$(n)])
    for r8_lane in range($(6)) {
      r8_value = tl.where(tl.load($(vsort_index_ptr) + ((((r8_z / $(128)) % $(256)) * $(128)) + (r8_lane % $(128))), dtype=tl.int64) == tl.cast((r8_z % $(128)), tl.int64), tl.load($(vmul_1_ptr) + ((((r8_z / $(128)) % $(256)) * $(6)) + (r8_lane % $(6))), dtype=tl.float32), r8_value)
    }
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vscatter_ptr) + r8_z, r8_value)
  }

def fusedScatterHead (n : Nat) (d : Scratch) := (fusedScatterWidth n d).surfaceBody.take 2

def fusedScatterLoop (n : Nat) (d : Scratch) :=
  match ((fusedScatterWidth n d).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def fusedScatterTail (n : Nat) (d : Scratch) := (fusedScatterWidth n d).surfaceBody.drop 3

theorem fusedScatter_code (d : Scratch) :
    (fusedScattered d).surfaceBody=(fusedScatterWidth 32768 d).surfaceBody := rfl

theorem fusedScatter_split (n : Nat) (d : Scratch) :
    (fusedScatterWidth n d).surfaceBody=fusedScatterHead n d ++
      [.forRangeDyn "r8_lane" (.constNat 0) (.constNat 6) (.constNat 1) (fusedScatterLoop n d)] ++
      fusedScatterTail n d := rfl

end
end VeriTile.Triton.FP.RouterScratch
