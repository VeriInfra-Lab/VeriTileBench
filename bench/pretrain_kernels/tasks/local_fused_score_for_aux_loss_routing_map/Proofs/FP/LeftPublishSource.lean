import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6400000

def auxLeftValueTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r7_z = tl.arange($(n))
    r7_lane = tl.arange($(128))
    r7_row_values = tl.load($(vwhere_ptr) + ((((r7_z[:, None] / $(128)) % $(256)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r7_other in range($(128)) {
      r7_other_value = tl.load($(vwhere_ptr) + ((((r7_z[:, None] / $(128)) % $(256)) * $(128)) + (r7_other % $(128))), dtype=tl.float32)
      r7_other_nan = r7_other_value != r7_other_value
      r7_row_nan = r7_row_values != r7_row_values
      r7_strict = (r7_other_nan & (~r7_row_nan)) | (((~r7_other_nan) & (~r7_row_nan)) & (r7_other_value > r7_row_values))
      r7_equal = (r7_other_nan & r7_row_nan) | (r7_other_value == r7_row_values)
      r7_rank = r7_rank + tl.where(r7_strict | (r7_equal & (r7_other < r7_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r7_selected = r7_rank == tl.cast((r7_z % $(128))[:, None], tl.int64)
    r7_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r7_cutoff in range($(128)) {
      r7_value = r7_value + tl.cast(tl.sum(r7_selected & (r7_lane[None, :] > r7_cutoff), axis=1), tl.int64)
    }
    r7_value = tl.load($(vwhere_ptr) + ((((r7_z / $(128)) % $(256)) * $(128)) + (tl.cast(r7_value, tl.uint32) % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vsort_value_ptr) + r7_z, r7_value)
  }

def auxLeftValueTailCode (n : Nat) (d : Scratch) := (auxLeftValueTailProgram n d).surfaceBody.drop 8
def auxLeftIndexTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r8_z = tl.arange($(n))
    r8_lane = tl.arange($(128))
    r8_row_values = tl.load($(vwhere_ptr) + ((((r8_z[:, None] / $(128)) % $(256)) * $(128)) + (r8_lane[None, :] % $(128))), dtype=tl.float32)
    r8_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r8_other in range($(128)) {
      r8_other_value = tl.load($(vwhere_ptr) + ((((r8_z[:, None] / $(128)) % $(256)) * $(128)) + (r8_other % $(128))), dtype=tl.float32)
      r8_other_nan = r8_other_value != r8_other_value
      r8_row_nan = r8_row_values != r8_row_values
      r8_strict = (r8_other_nan & (~r8_row_nan)) | (((~r8_other_nan) & (~r8_row_nan)) & (r8_other_value > r8_row_values))
      r8_equal = (r8_other_nan & r8_row_nan) | (r8_other_value == r8_row_values)
      r8_rank = r8_rank + tl.where(r8_strict | (r8_equal & (r8_other < r8_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r8_selected = r8_rank == tl.cast((r8_z % $(128))[:, None], tl.int64)
    r8_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r8_cutoff in range($(128)) {
      r8_value = r8_value + tl.cast(tl.sum(r8_selected & (r8_lane[None, :] > r8_cutoff), axis=1), tl.int64)
    }
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vsort_index_ptr) + r8_z, r8_value)
  }

def auxLeftIndexTailCode (n : Nat) (d : Scratch) := (auxLeftIndexTailProgram n d).surfaceBody.drop 8

end
end VeriTile.Triton.FP.RouterScratch
