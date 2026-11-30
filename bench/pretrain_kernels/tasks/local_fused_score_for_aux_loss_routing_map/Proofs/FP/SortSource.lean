import bench.pretrain_kernels.tasks.local_fused_score_for_aux_loss_routing_map.Proofs.FP.FusedRouteBiasAuxMapSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.FusedRouteBias.AuxMap
noncomputable section
set_option maxRecDepth 25000

def auxLeftScratch : Scratch := plainScratch Bool.false

def auxRightScratch : Scratch :=
  {plainScratch Bool.true with clean:="candidate_vdiv"}

def auxLeftSortedValue (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r7_z = tl.arange($(32768))
    r7_lane = tl.arange($(128))
    r7_row_values = tl.load($(vwhere_ptr) + ((((r7_z[:, None] / $(128)) % $(256)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r7_other in range($(128)) {
      r7_other_value = tl.load($(vwhere_ptr) + ((((r7_z[:, None] / $(128)) % $(256)) * $(128)) + (r7_other % $(128))), dtype=tl.float32)
      r7_other_nan = r7_other_value != r7_other_value
      r7_row_nan = r7_row_values != r7_row_values
      r7_strict = (r7_other_nan & (~r7_row_nan)) | (((~r7_other_nan) & (~r7_row_nan)) & (r7_other_value > r7_row_values))
      r7_equal = (r7_other_nan & r7_row_nan) | (r7_other_value == r7_row_values)
      r7_rank = r7_rank + tl.where(r7_strict | (r7_equal & (r7_other < r7_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r7_selected = r7_rank == tl.cast((r7_z % $(128))[:, None], tl.int64)
    r7_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r7_cutoff in range($(128)) {
      r7_value = r7_value + tl.cast(tl.sum(r7_selected & (r7_lane[None, :] > r7_cutoff), axis=1), tl.int64)
    }
    r7_value = tl.load($(vwhere_ptr) + ((((r7_z / $(128)) % $(256)) * $(128)) + (tl.cast(r7_value, tl.uint32) % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(32768)])
    tl.store($(vsort_value_ptr) + r7_z, r7_value)
  }

theorem auxLeftSortedValue_exact : auxLeftSortedValue auxLeftScratch = original7 := rfl

def auxLeftSortedIndex (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r8_z = tl.arange($(32768))
    r8_lane = tl.arange($(128))
    r8_row_values = tl.load($(vwhere_ptr) + ((((r8_z[:, None] / $(128)) % $(256)) * $(128)) + (r8_lane[None, :] % $(128))), dtype=tl.float32)
    r8_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r8_other in range($(128)) {
      r8_other_value = tl.load($(vwhere_ptr) + ((((r8_z[:, None] / $(128)) % $(256)) * $(128)) + (r8_other % $(128))), dtype=tl.float32)
      r8_other_nan = r8_other_value != r8_other_value
      r8_row_nan = r8_row_values != r8_row_values
      r8_strict = (r8_other_nan & (~r8_row_nan)) | (((~r8_other_nan) & (~r8_row_nan)) & (r8_other_value > r8_row_values))
      r8_equal = (r8_other_nan & r8_row_nan) | (r8_other_value == r8_row_values)
      r8_rank = r8_rank + tl.where(r8_strict | (r8_equal & (r8_other < r8_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r8_selected = r8_rank == tl.cast((r8_z % $(128))[:, None], tl.int64)
    r8_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r8_cutoff in range($(128)) {
      r8_value = r8_value + tl.cast(tl.sum(r8_selected & (r8_lane[None, :] > r8_cutoff), axis=1), tl.int64)
    }
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(vsort_index_ptr) + r8_z, r8_value)
  }

theorem auxLeftSortedIndex_exact : auxLeftSortedIndex auxLeftScratch = original8 := rfl

def auxRightSortedValue (scratch : Scratch) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := scratch.clean
  let candidate_vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r4_z = tl.arange($(32768))
    r4_lane = tl.arange($(128))
    r4_row_values = tl.load($(candidate_vdiv_ptr) + ((((r4_z[:, None] / $(128)) % $(256)) * $(128)) + (r4_lane[None, :] % $(128))), dtype=tl.float32)
    r4_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r4_other in range($(128)) {
      r4_other_value = tl.load($(candidate_vdiv_ptr) + ((((r4_z[:, None] / $(128)) % $(256)) * $(128)) + (r4_other % $(128))), dtype=tl.float32)
      r4_other_nan = r4_other_value != r4_other_value
      r4_row_nan = r4_row_values != r4_row_values
      r4_strict = (r4_other_nan & (~r4_row_nan)) | (((~r4_other_nan) & (~r4_row_nan)) & (r4_other_value > r4_row_values))
      r4_equal = (r4_other_nan & r4_row_nan) | (r4_other_value == r4_row_values)
      r4_rank = r4_rank + tl.where(r4_strict | (r4_equal & (r4_other < r4_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r4_selected = r4_rank == tl.cast((r4_z % $(128))[:, None], tl.int64)
    r4_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r4_cutoff in range($(128)) {
      r4_value = r4_value + tl.cast(tl.sum(r4_selected & (r4_lane[None, :] > r4_cutoff), axis=1), tl.int64)
    }
    r4_value = tl.load($(candidate_vdiv_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (tl.cast(r4_value, tl.uint32) % $(128))), dtype=tl.float32)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(32768)])
    tl.store($(candidate_vsort_value_ptr) + r4_z, r4_value)
  }

theorem auxRightSortedValue_exact : auxRightSortedValue auxRightScratch = candidate4 := rfl

def auxRightSortedIndex (scratch : Scratch) : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := scratch.clean
  let candidate_vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r5_z = tl.arange($(32768))
    r5_lane = tl.arange($(128))
    r5_row_values = tl.load($(candidate_vdiv_ptr) + ((((r5_z[:, None] / $(128)) % $(256)) * $(128)) + (r5_lane[None, :] % $(128))), dtype=tl.float32)
    r5_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r5_other in range($(128)) {
      r5_other_value = tl.load($(candidate_vdiv_ptr) + ((((r5_z[:, None] / $(128)) % $(256)) * $(128)) + (r5_other % $(128))), dtype=tl.float32)
      r5_other_nan = r5_other_value != r5_other_value
      r5_row_nan = r5_row_values != r5_row_values
      r5_strict = (r5_other_nan & (~r5_row_nan)) | (((~r5_other_nan) & (~r5_row_nan)) & (r5_other_value > r5_row_values))
      r5_equal = (r5_other_nan & r5_row_nan) | (r5_other_value == r5_row_values)
      r5_rank = r5_rank + tl.where(r5_strict | (r5_equal & (r5_other < r5_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r5_selected = r5_rank == tl.cast((r5_z % $(128))[:, None], tl.int64)
    r5_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r5_cutoff in range($(128)) {
      r5_value = r5_value + tl.cast(tl.sum(r5_selected & (r5_lane[None, :] > r5_cutoff), axis=1), tl.int64)
    }
    r5_value = tl.broadcast_to(r5_value, [$(32768)])
    tl.store($(candidate_vsort_index_ptr) + r5_z, r5_value)
  }

theorem auxRightSortedIndex_exact : auxRightSortedIndex auxRightScratch = candidate5 := rfl

end
end VeriTile.Triton.FP.RouterScratch
