import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section
set_option maxHeartbeats 5400000

def backwardScatterWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let input1_ptr : RegionName := "input1"
  let vscatter_add_ptr : RegionName := scratch.scattered
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(n)])
    for r5_lane in range($(8)) {
      r5_value = tl.where(tl.load($(vsort_index_ptr) + ((((r5_z / $(4096)) % $(256)) * $(4096)) + (r5_lane % $(4096))), dtype=tl.int64) == tl.cast((r5_z % $(4096)), tl.int64), (r5_value + tl.load($(input1_ptr) + ((((r5_z / $(4096)) % $(256)) * $(8)) + (r5_lane % $(8))), dtype=tl.bfloat16)), r5_value)
    }
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vscatter_add_ptr) + r5_z, r5_value)
  }


def scatterHead (n : Nat) (d : Scratch) := (backwardScatterWidth n d).surfaceBody.take 2

def scatterLoop (n : Nat) (d : Scratch) :=
  match ((backwardScatterWidth n d).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def scatterTail (n : Nat) (d : Scratch) := (backwardScatterWidth n d).surfaceBody.drop 3

theorem scatter_code (d : Scratch) :
    (backwardScatter d).surfaceBody=(backwardScatterWidth 1048576 d).surfaceBody := rfl

theorem scatter_split (n : Nat) (d : Scratch) :
    (backwardScatterWidth n d).surfaceBody= scatterHead n d ++
      [.forRangeDyn "r5_lane" (.constNat 0) (.constNat 8) (.constNat 1) (scatterLoop n d)] ++
      scatterTail n d := rfl

end
end VeriTile.Triton.FP.StableTopKScratch
