import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.StableTopKScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6400000

def valueTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r3_z = tl.arange($(n))
    r3_lane = tl.arange($(4096))
    r3_row_values = tl.load($(vwhere_ptr) + ((((r3_z[:, None] / $(4096)) % $(256)) * $(4096)) + (r3_lane[None, :] % $(4096))), dtype=tl.bfloat16)
    r3_rank = tl.full([$(n), $(4096)], $(0), dtype=tl.int64)
    for r3_other in range($(4096)) {
      r3_other_value = tl.load($(vwhere_ptr) + ((((r3_z[:, None] / $(4096)) % $(256)) * $(4096)) + (r3_other % $(4096))), dtype=tl.bfloat16)
      r3_other_nan = r3_other_value != r3_other_value
      r3_row_nan = r3_row_values != r3_row_values
      r3_strict = (r3_other_nan & (~r3_row_nan)) | (((~r3_other_nan) & (~r3_row_nan)) & (r3_other_value > r3_row_values))
      r3_equal = (r3_other_nan & r3_row_nan) | (r3_other_value == r3_row_values)
      r3_rank = r3_rank + tl.where(r3_strict | (r3_equal & (r3_other < r3_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r3_selected = r3_rank == tl.cast((r3_z % $(4096))[:, None], tl.int64)
    r3_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r3_cutoff in range($(4096)) {
      r3_value = r3_value + tl.cast(tl.sum(r3_selected & (r3_lane[None, :] > r3_cutoff), axis=1), tl.int64)
    }
    r3_value = tl.load($(vwhere_ptr) + ((((r3_z / $(4096)) % $(256)) * $(4096)) + (tl.cast(r3_value, tl.uint32) % $(4096))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vsort_value_ptr) + r3_z, r3_value)
  }

def valueTailCode (n : Nat) (d : Scratch) := (valueTailProgram n d).surfaceBody.drop 8

def indexTailProgram (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r4_z = tl.arange($(n))
    r4_lane = tl.arange($(4096))
    r4_row_values = tl.load($(vwhere_ptr) + ((((r4_z[:, None] / $(4096)) % $(256)) * $(4096)) + (r4_lane[None, :] % $(4096))), dtype=tl.bfloat16)
    r4_rank = tl.full([$(n), $(4096)], $(0), dtype=tl.int64)
    for r4_other in range($(4096)) {
      r4_other_value = tl.load($(vwhere_ptr) + ((((r4_z[:, None] / $(4096)) % $(256)) * $(4096)) + (r4_other % $(4096))), dtype=tl.bfloat16)
      r4_other_nan = r4_other_value != r4_other_value
      r4_row_nan = r4_row_values != r4_row_values
      r4_strict = (r4_other_nan & (~r4_row_nan)) | (((~r4_other_nan) & (~r4_row_nan)) & (r4_other_value > r4_row_values))
      r4_equal = (r4_other_nan & r4_row_nan) | (r4_other_value == r4_row_values)
      r4_rank = r4_rank + tl.where(r4_strict | (r4_equal & (r4_other < r4_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r4_selected = r4_rank == tl.cast((r4_z % $(4096))[:, None], tl.int64)
    r4_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r4_cutoff in range($(4096)) {
      r4_value = r4_value + tl.cast(tl.sum(r4_selected & (r4_lane[None, :] > r4_cutoff), axis=1), tl.int64)
    }
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vsort_index_ptr) + r4_z, r4_value)
  }

def indexTailCode (n : Nat) (d : Scratch) := (indexTailProgram n d).surfaceBody.drop 8

end
end VeriTile.Triton.FP.StableTopKScratch
