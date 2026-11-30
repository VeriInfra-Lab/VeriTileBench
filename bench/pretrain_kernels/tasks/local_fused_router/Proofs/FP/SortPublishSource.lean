import bench.pretrain_kernels.tasks.local_route.Proofs.FP.SortPublishSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6400000

def fusedValueTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r1_z = tl.arange($(n))
    r1_lane = tl.arange($(128))
    r1_row_values = tl.load($(vwhere_ptr) + ((((r1_z[:, None] / $(128)) % $(256)) * $(128)) + (r1_lane[None, :] % $(128))), dtype=tl.float32)
    r1_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r1_other in range($(128)) {
      r1_other_value = tl.load($(vwhere_ptr) + ((((r1_z[:, None] / $(128)) % $(256)) * $(128)) + (r1_other % $(128))), dtype=tl.float32)
      r1_other_nan = r1_other_value != r1_other_value
      r1_row_nan = r1_row_values != r1_row_values
      r1_strict = (r1_other_nan & (~r1_row_nan)) | (((~r1_other_nan) & (~r1_row_nan)) & (r1_other_value > r1_row_values))
      r1_equal = (r1_other_nan & r1_row_nan) | (r1_other_value == r1_row_values)
      r1_rank = r1_rank + tl.where(r1_strict | (r1_equal & (r1_other < r1_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r1_selected = r1_rank == tl.cast((r1_z % $(128))[:, None], tl.int64)
    r1_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r1_cutoff in range($(128)) {
      r1_value = r1_value + tl.cast(tl.sum(r1_selected & (r1_lane[None, :] > r1_cutoff), axis=1), tl.int64)
    }
    r1_value = tl.load($(vwhere_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (tl.cast(r1_value, tl.uint32) % $(128))), dtype=tl.float32)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vsort_value_ptr) + r1_z, r1_value)
  }

def fusedValueTailCode (n : Nat) (d : Scratch) := (fusedValueTailProgram n d).surfaceBody.drop 8
def fusedIndexTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r2_z = tl.arange($(n))
    r2_lane = tl.arange($(128))
    r2_row_values = tl.load($(vwhere_ptr) + ((((r2_z[:, None] / $(128)) % $(256)) * $(128)) + (r2_lane[None, :] % $(128))), dtype=tl.float32)
    r2_rank = tl.full([$(n), $(128)], $(0), dtype=tl.int64)
    for r2_other in range($(128)) {
      r2_other_value = tl.load($(vwhere_ptr) + ((((r2_z[:, None] / $(128)) % $(256)) * $(128)) + (r2_other % $(128))), dtype=tl.float32)
      r2_other_nan = r2_other_value != r2_other_value
      r2_row_nan = r2_row_values != r2_row_values
      r2_strict = (r2_other_nan & (~r2_row_nan)) | (((~r2_other_nan) & (~r2_row_nan)) & (r2_other_value > r2_row_values))
      r2_equal = (r2_other_nan & r2_row_nan) | (r2_other_value == r2_row_values)
      r2_rank = r2_rank + tl.where(r2_strict | (r2_equal & (r2_other < r2_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r2_selected = r2_rank == tl.cast((r2_z % $(128))[:, None], tl.int64)
    r2_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r2_cutoff in range($(128)) {
      r2_value = r2_value + tl.cast(tl.sum(r2_selected & (r2_lane[None, :] > r2_cutoff), axis=1), tl.int64)
    }
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vsort_index_ptr) + r2_z, r2_value)
  }

def fusedIndexTailCode (n : Nat) (d : Scratch) := (fusedIndexTailProgram n d).surfaceBody.drop 8

end
end VeriTile.Triton.FP.RouterScratch
