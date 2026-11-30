import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6400000

def auxRightValueTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r4_z = tl.arange($(n))
    r4_lane = tl.arange($(128))
    r4_row_values = tl.load($(vwhere_ptr) + ((((r4_z[:, None] / $(128)) % $(256)) * $(128)) + (r4_lane[None, :] % $(128))), dtype=tl.float32)
    r4_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r4_other in range($(128)) {
      r4_other_value = tl.load($(vwhere_ptr) + ((((r4_z[:, None] / $(128)) % $(256)) * $(128)) + (r4_other % $(128))), dtype=tl.float32)
      r4_other_nan = r4_other_value != r4_other_value
      r4_row_nan = r4_row_values != r4_row_values
      r4_strict = (r4_other_nan & (~r4_row_nan)) | (((~r4_other_nan) & (~r4_row_nan)) & (r4_other_value > r4_row_values))
      r4_equal = (r4_other_nan & r4_row_nan) | (r4_other_value == r4_row_values)
      r4_rank = r4_rank + tl.where(r4_strict | (r4_equal & (r4_other < r4_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r4_selected = r4_rank == tl.cast((r4_z % $(128))[:, None], tl.int64)
    r4_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r4_cutoff in range($(128)) {
      r4_value = r4_value + tl.cast(tl.sum(r4_selected & (r4_lane[None, :] > r4_cutoff), axis=1), tl.int64)
    }
    r4_value = tl.load($(vwhere_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (tl.cast(r4_value, tl.uint32) % $(128))), dtype=tl.float32)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vsort_value_ptr) + r4_z, r4_value)
  }

def auxRightValueTailCode (n : Nat) (d : Scratch) := (auxRightValueTailProgram n d).surfaceBody.drop 8
def auxRightIndexTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r5_z = tl.arange($(n))
    r5_lane = tl.arange($(128))
    r5_row_values = tl.load($(vwhere_ptr) + ((((r5_z[:, None] / $(128)) % $(256)) * $(128)) + (r5_lane[None, :] % $(128))), dtype=tl.float32)
    r5_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r5_other in range($(128)) {
      r5_other_value = tl.load($(vwhere_ptr) + ((((r5_z[:, None] / $(128)) % $(256)) * $(128)) + (r5_other % $(128))), dtype=tl.float32)
      r5_other_nan = r5_other_value != r5_other_value
      r5_row_nan = r5_row_values != r5_row_values
      r5_strict = (r5_other_nan & (~r5_row_nan)) | (((~r5_other_nan) & (~r5_row_nan)) & (r5_other_value > r5_row_values))
      r5_equal = (r5_other_nan & r5_row_nan) | (r5_other_value == r5_row_values)
      r5_rank = r5_rank + tl.where(r5_strict | (r5_equal & (r5_other < r5_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r5_selected = r5_rank == tl.cast((r5_z % $(128))[:, None], tl.int64)
    r5_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r5_cutoff in range($(128)) {
      r5_value = r5_value + tl.cast(tl.sum(r5_selected & (r5_lane[None, :] > r5_cutoff), axis=1), tl.int64)
    }
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vsort_index_ptr) + r5_z, r5_value)
  }

def auxRightIndexTailCode (n : Nat) (d : Scratch) := (auxRightIndexTailProgram n d).surfaceBody.drop 8

end
end VeriTile.Triton.FP.RouterScratch
