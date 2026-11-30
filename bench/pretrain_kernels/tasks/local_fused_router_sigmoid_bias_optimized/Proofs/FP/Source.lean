import bench.pretrain_kernels.tasks.local_fused_router_sigmoid_bias_optimized.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.FusedRouteBias.Optimized
open VeriTile Triton
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def original0 : ComputeKernel :=
  let literal_nan_ptr : RegionName := "literal_nan"
  triton {
    r0_z = tl.arange($(1))
    r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
    tl.store($(literal_nan_ptr) + r0_z, r0_value)
  }

def original1 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  triton {
    r1_z = tl.arange($(16))
    r1_value = (tl.cast(r1_z, tl.int64) * tl.full([], $(17), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(16)])
    tl.store($(vmul_ptr) + r1_z, r1_value)
  }

def original2 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r2_z = tl.arange($(16))
    r2_value = (tl.load($(vmul_ptr) + r2_z, dtype=tl.int64) + tl.full([], $(7), dtype=tl.int64))
    r2_value = tl.broadcast_to(r2_value, [$(16)])
    tl.store($(vadd_ptr) + r2_z, r2_value)
  }

def original3 : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vremainder_ptr : RegionName := "vremainder"
  triton {
    r3_z = tl.arange($(16))
    r3_value = (tl.load($(vadd_ptr) + r3_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(16)])
    tl.store($(vremainder_ptr) + r3_z, r3_value)
  }

def original4 : ComputeKernel :=
  let vremainder_ptr : RegionName := "vremainder"
  let vindex_put_ptr : RegionName := "vindex_put"
  triton {
    r4_z = tl.arange($(128))
    r4_value = 0.0
    for r4_lane in range($(16)) {
      r4_value = tl.where(tl.load($(vremainder_ptr) + (r4_lane % $(16)), dtype=tl.int64) == r4_z, (0.05 + r4_lane * 0.002), r4_value)
    }
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(128)])
    tl.store($(vindex_put_ptr) + r4_z, r4_value)
  }

def original5 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  triton {
    r5_z = tl.arange($(2176))
    r5_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r5_z / $(128)) % $(17)) * $(128)) + (r5_z % $(128))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(2176)])
    tl.store($(vsigmoid_ptr) + r5_z, r5_value)
  }

def original6 : ComputeKernel :=
  let vindex_put_ptr : RegionName := "vindex_put"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r6_z = tl.arange($(2176))
    r6_value = (tl.load($(vsigmoid_ptr) + ((((r6_z / $(128)) % $(17)) * $(128)) + (r6_z % $(128))), dtype=tl.float32) + tl.load($(vindex_put_ptr) + (r6_z % $(128)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(2176)])
    tl.store($(vadd_1_ptr) + r6_z, r6_value)
  }

def original7 : ComputeKernel :=
  let vadd_1_ptr : RegionName := "vadd_1"
  let visnan_ptr : RegionName := "visnan"
  triton {
    r7_z = tl.arange($(2176))
    r7_value = (tl.load($(vadd_1_ptr) + ((((r7_z / $(128)) % $(17)) * $(128)) + (r7_z % $(128))), dtype=tl.float32) != tl.load($(vadd_1_ptr) + ((((r7_z / $(128)) % $(17)) * $(128)) + (r7_z % $(128))), dtype=tl.float32))
    r7_value = tl.broadcast_to(r7_value, [$(2176)])
    tl.store($(visnan_ptr) + r7_z, r7_value)
  }

def original8 : ComputeKernel :=
  let literal_nan_ptr : RegionName := "literal_nan"
  let vadd_1_ptr : RegionName := "vadd_1"
  let visnan_ptr : RegionName := "visnan"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r8_z = tl.arange($(2176))
    r8_value = tl.where(tl.load($(visnan_ptr) + ((((r8_z / $(128)) % $(17)) * $(128)) + (r8_z % $(128))), dtype=tl.int1), tl.load($(literal_nan_ptr) + $(0), dtype=tl.float32), tl.load($(vadd_1_ptr) + ((((r8_z / $(128)) % $(17)) * $(128)) + (r8_z % $(128))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(2176)])
    tl.store($(vwhere_ptr) + r8_z, r8_value)
  }

def original9 : ComputeKernel :=
  let vwhere_ptr : RegionName := "vwhere"
  let vsort_value_ptr : RegionName := "vsort_value"
  triton {
    r9_z = tl.arange($(2176))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(vwhere_ptr) + ((((r9_z[:, None] / $(128)) % $(17)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_rank = tl.full([$(2176), $(128)], $(0), dtype=tl.int64)
    for r9_other in range($(128)) {
      r9_other_value = tl.load($(vwhere_ptr) + ((((r9_z[:, None] / $(128)) % $(17)) * $(128)) + (r9_other % $(128))), dtype=tl.float32)
      r9_other_nan = r9_other_value != r9_other_value
      r9_row_nan = r9_row_values != r9_row_values
      r9_strict = (r9_other_nan & (~r9_row_nan)) | (((~r9_other_nan) & (~r9_row_nan)) & (r9_other_value > r9_row_values))
      r9_equal = (r9_other_nan & r9_row_nan) | (r9_other_value == r9_row_values)
      r9_rank = r9_rank + tl.where(r9_strict | (r9_equal & (r9_other < r9_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r9_selected = r9_rank == tl.cast((r9_z % $(128))[:, None], tl.int64)
    r9_value = tl.full([$(2176)], $(0), dtype=tl.int64)
    for r9_cutoff in range($(128)) {
      r9_value = r9_value + tl.cast(tl.sum(r9_selected & (r9_lane[None, :] > r9_cutoff), axis=1), tl.int64)
    }
    r9_value = tl.load($(vwhere_ptr) + ((((r9_z / $(128)) % $(17)) * $(128)) + (tl.cast(r9_value, tl.uint32) % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(2176)])
    tl.store($(vsort_value_ptr) + r9_z, r9_value)
  }

def original10 : ComputeKernel :=
  let vwhere_ptr : RegionName := "vwhere"
  let vsort_index_ptr : RegionName := "vsort_index"
  triton {
    r10_z = tl.arange($(2176))
    r10_lane = tl.arange($(128))
    r10_row_values = tl.load($(vwhere_ptr) + ((((r10_z[:, None] / $(128)) % $(17)) * $(128)) + (r10_lane[None, :] % $(128))), dtype=tl.float32)
    r10_rank = tl.full([$(2176), $(128)], $(0), dtype=tl.int64)
    for r10_other in range($(128)) {
      r10_other_value = tl.load($(vwhere_ptr) + ((((r10_z[:, None] / $(128)) % $(17)) * $(128)) + (r10_other % $(128))), dtype=tl.float32)
      r10_other_nan = r10_other_value != r10_other_value
      r10_row_nan = r10_row_values != r10_row_values
      r10_strict = (r10_other_nan & (~r10_row_nan)) | (((~r10_other_nan) & (~r10_row_nan)) & (r10_other_value > r10_row_values))
      r10_equal = (r10_other_nan & r10_row_nan) | (r10_other_value == r10_row_values)
      r10_rank = r10_rank + tl.where(r10_strict | (r10_equal & (r10_other < r10_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r10_selected = r10_rank == tl.cast((r10_z % $(128))[:, None], tl.int64)
    r10_value = tl.full([$(2176)], $(0), dtype=tl.int64)
    for r10_cutoff in range($(128)) {
      r10_value = r10_value + tl.cast(tl.sum(r10_selected & (r10_lane[None, :] > r10_cutoff), axis=1), tl.int64)
    }
    r10_value = tl.broadcast_to(r10_value, [$(2176)])
    tl.store($(vsort_index_ptr) + r10_z, r10_value)
  }

def original11 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vsort_index_ptr : RegionName := "vsort_index"
  let vgather_1_ptr : RegionName := "vgather_1"
  triton {
    r11_z = tl.arange($(272))
    r11_value = tl.load($(vsigmoid_ptr) + ((((r11_z / $(16)) % $(17)) * $(128)) + (tl.load($(vsort_index_ptr) + ((((r11_z / $(16)) % $(17)) * $(128)) + (r11_z % $(16))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(272)])
    tl.store($(vgather_1_ptr) + r11_z, r11_value)
  }

def original12 : ComputeKernel :=
  let vgather_1_ptr : RegionName := "vgather_1"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r12_z = tl.arange($(17))
    r12_lane = tl.arange($(16))
    r12_value = tl.sum(tl.load($(vgather_1_ptr) + ((r12_z[:, None] * $(16)) + r12_lane[None, :]), dtype=tl.float32), axis=1)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(17)])
    tl.store($(vsum_1_ptr) + r12_z, r12_value)
  }

def original13 : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r13_z = tl.arange($(17))
    r13_value = (tl.load($(vsum_1_ptr) + r13_z, dtype=tl.float32) + 0.00000000000000000001)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(17)])
    tl.store($(vadd_2_ptr) + r13_z, r13_value)
  }

def original14 : ComputeKernel :=
  let vgather_1_ptr : RegionName := "vgather_1"
  let vadd_2_ptr : RegionName := "vadd_2"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r14_z = tl.arange($(272))
    r14_value = (tl.load($(vgather_1_ptr) + ((((r14_z / $(16)) % $(17)) * $(16)) + (r14_z % $(16))), dtype=tl.float32) / tl.load($(vadd_2_ptr) + ((r14_z / $(16)) % $(17)), dtype=tl.float32))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(272)])
    tl.store($(vdiv_ptr) + r14_z, r14_value)
  }

def original15 : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r15_z = tl.arange($(272))
    r15_value = (tl.load($(vdiv_ptr) + ((((r15_z / $(16)) % $(17)) * $(16)) + (r15_z % $(16))), dtype=tl.float32) * 2.826)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(272)])
    tl.store($(vmul_1_ptr) + r15_z, r15_value)
  }

def original16 : ComputeKernel :=
  let vsort_index_ptr : RegionName := "vsort_index"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    r16_z = tl.arange($(2176))
    r16_value = tl.broadcast_to(0.0, [$(2176)])
    for r16_lane in range($(16)) {
      r16_value = tl.where(tl.load($(vsort_index_ptr) + ((((r16_z / $(128)) % $(17)) * $(128)) + (r16_lane % $(128))), dtype=tl.int64) == tl.cast((r16_z % $(128)), tl.int64), tl.load($(vmul_1_ptr) + ((((r16_z / $(128)) % $(17)) * $(16)) + (r16_lane % $(16))), dtype=tl.float32), r16_value)
    }
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(2176)])
    tl.store($(vscatter_ptr) + r16_z, r16_value)
  }

def original17 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    z = tl.arange($(2176))
    value = tl.load($(vscatter_ptr) + ((((z / $(128)) % $(17)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2176)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.original.surfaceBody =
  original0.surfaceBody ++
  original1.surfaceBody ++
  original2.surfaceBody ++
  original3.surfaceBody ++
  original4.surfaceBody ++
  original5.surfaceBody ++
  original6.surfaceBody ++
  original7.surfaceBody ++
  original8.surfaceBody ++
  original9.surfaceBody ++
  original10.surfaceBody ++
  original11.surfaceBody ++
  original12.surfaceBody ++
  original13.surfaceBody ++
  original14.surfaceBody ++
  original15.surfaceBody ++
  original16.surfaceBody ++
  original17.surfaceBody := rfl

#axiomsClean original_source

def candidate0 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(16))
    r0_value = (tl.cast(r0_z, tl.int64) * tl.full([], $(17), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(16)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate1 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r1_z = tl.arange($(16))
    r1_value = (tl.load($(candidate_vmul_ptr) + r1_z, dtype=tl.int64) + tl.full([], $(7), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(16)])
    tl.store($(candidate_vadd_ptr) + r1_z, r1_value)
  }

def candidate2 : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  triton {
    r2_z = tl.arange($(16))
    r2_value = (tl.load($(candidate_vadd_ptr) + r2_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r2_value = tl.broadcast_to(r2_value, [$(16)])
    tl.store($(candidate_vremainder_ptr) + r2_z, r2_value)
  }

def candidate3 : ComputeKernel :=
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  triton {
    r3_z = tl.arange($(128))
    r3_value = 0.0
    for r3_lane in range($(16)) {
      r3_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r3_lane % $(16)), dtype=tl.int64) == r3_z, (0.05 + r3_lane * 0.002), r3_value)
    }
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(128)])
    tl.store($(candidate_vindex_put_ptr) + r3_z, r3_value)
  }

def candidate4 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  triton {
    r4_z = tl.arange($(2176))
    r4_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r4_z / $(128)) % $(17)) * $(128)) + (r4_z % $(128))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(2176)])
    tl.store($(candidate_vsigmoid_ptr) + r4_z, r4_value)
  }

def candidate5 : ComputeKernel :=
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r5_z = tl.arange($(2176))
    r5_value = (tl.load($(candidate_vsigmoid_ptr) + ((((r5_z / $(128)) % $(17)) * $(128)) + (r5_z % $(128))), dtype=tl.float32) + tl.load($(candidate_vindex_put_ptr) + (r5_z % $(128)), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(2176)])
    tl.store($(candidate_vadd_1_ptr) + r5_z, r5_value)
  }

def candidate6 : ComputeKernel :=
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vsort_value_ptr : RegionName := "candidate_vsort_value"
  triton {
    r6_z = tl.arange($(2176))
    r6_lane = tl.arange($(128))
    r6_row_values = tl.load($(candidate_vadd_1_ptr) + ((((r6_z[:, None] / $(128)) % $(17)) * $(128)) + (r6_lane[None, :] % $(128))), dtype=tl.float32)
    r6_rank = tl.full([$(2176), $(128)], $(0), dtype=tl.int64)
    for r6_other in range($(128)) {
      r6_other_value = tl.load($(candidate_vadd_1_ptr) + ((((r6_z[:, None] / $(128)) % $(17)) * $(128)) + (r6_other % $(128))), dtype=tl.float32)
      r6_other_nan = r6_other_value != r6_other_value
      r6_row_nan = r6_row_values != r6_row_values
      r6_strict = (r6_other_nan & (~r6_row_nan)) | (((~r6_other_nan) & (~r6_row_nan)) & (r6_other_value > r6_row_values))
      r6_equal = (r6_other_nan & r6_row_nan) | (r6_other_value == r6_row_values)
      r6_rank = r6_rank + tl.where(r6_strict | (r6_equal & (r6_other < r6_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r6_selected = r6_rank == tl.cast((r6_z % $(128))[:, None], tl.int64)
    r6_value = tl.full([$(2176)], $(0), dtype=tl.int64)
    for r6_cutoff in range($(128)) {
      r6_value = r6_value + tl.cast(tl.sum(r6_selected & (r6_lane[None, :] > r6_cutoff), axis=1), tl.int64)
    }
    r6_value = tl.load($(candidate_vadd_1_ptr) + ((((r6_z / $(128)) % $(17)) * $(128)) + (tl.cast(r6_value, tl.uint32) % $(128))), dtype=tl.float32)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(2176)])
    tl.store($(candidate_vsort_value_ptr) + r6_z, r6_value)
  }

def candidate7 : ComputeKernel :=
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  triton {
    r7_z = tl.arange($(2176))
    r7_lane = tl.arange($(128))
    r7_row_values = tl.load($(candidate_vadd_1_ptr) + ((((r7_z[:, None] / $(128)) % $(17)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_rank = tl.full([$(2176), $(128)], $(0), dtype=tl.int64)
    for r7_other in range($(128)) {
      r7_other_value = tl.load($(candidate_vadd_1_ptr) + ((((r7_z[:, None] / $(128)) % $(17)) * $(128)) + (r7_other % $(128))), dtype=tl.float32)
      r7_other_nan = r7_other_value != r7_other_value
      r7_row_nan = r7_row_values != r7_row_values
      r7_strict = (r7_other_nan & (~r7_row_nan)) | (((~r7_other_nan) & (~r7_row_nan)) & (r7_other_value > r7_row_values))
      r7_equal = (r7_other_nan & r7_row_nan) | (r7_other_value == r7_row_values)
      r7_rank = r7_rank + tl.where(r7_strict | (r7_equal & (r7_other < r7_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r7_selected = r7_rank == tl.cast((r7_z % $(128))[:, None], tl.int64)
    r7_value = tl.full([$(2176)], $(0), dtype=tl.int64)
    for r7_cutoff in range($(128)) {
      r7_value = r7_value + tl.cast(tl.sum(r7_selected & (r7_lane[None, :] > r7_cutoff), axis=1), tl.int64)
    }
    r7_value = tl.broadcast_to(r7_value, [$(2176)])
    tl.store($(candidate_vsort_index_ptr) + r7_z, r7_value)
  }

def candidate8 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  triton {
    r8_z = tl.arange($(272))
    r8_value = tl.load($(candidate_vsigmoid_ptr) + ((((r8_z / $(16)) % $(17)) * $(128)) + (tl.load($(candidate_vsort_index_ptr) + ((((r8_z / $(16)) % $(17)) * $(128)) + (r8_z % $(16))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(272)])
    tl.store($(candidate_vgather_ptr) + r8_z, r8_value)
  }

def candidate9 : ComputeKernel :=
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r9_z = tl.arange($(17))
    r9_lane = tl.arange($(16))
    r9_value = tl.sum(tl.load($(candidate_vgather_ptr) + ((r9_z[:, None] * $(16)) + r9_lane[None, :]), dtype=tl.float32), axis=1)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(17)])
    tl.store($(candidate_vsum_1_ptr) + r9_z, r9_value)
  }

def candidate10 : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r10_z = tl.arange($(17))
    r10_value = (tl.load($(candidate_vsum_1_ptr) + r10_z, dtype=tl.float32) + 0.00000000000000000001)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(17)])
    tl.store($(candidate_vadd_2_ptr) + r10_z, r10_value)
  }

def candidate11 : ComputeKernel :=
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r11_z = tl.arange($(272))
    r11_value = (tl.load($(candidate_vgather_ptr) + ((((r11_z / $(16)) % $(17)) * $(16)) + (r11_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_2_ptr) + ((r11_z / $(16)) % $(17)), dtype=tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(272)])
    tl.store($(candidate_vdiv_ptr) + r11_z, r11_value)
  }

def candidate12 : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r12_z = tl.arange($(272))
    r12_value = (tl.load($(candidate_vdiv_ptr) + ((((r12_z / $(16)) % $(17)) * $(16)) + (r12_z % $(16))), dtype=tl.float32) * 2.826)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(272)])
    tl.store($(candidate_vmul_1_ptr) + r12_z, r12_value)
  }

def candidate13 : ComputeKernel :=
  let candidate_vsort_index_ptr : RegionName := "candidate_vsort_index"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  triton {
    r13_z = tl.arange($(2176))
    r13_value = tl.broadcast_to(0.0, [$(2176)])
    for r13_lane in range($(16)) {
      r13_value = tl.where(tl.load($(candidate_vsort_index_ptr) + ((((r13_z / $(128)) % $(17)) * $(128)) + (r13_lane % $(128))), dtype=tl.int64) == tl.cast((r13_z % $(128)), tl.int64), tl.load($(candidate_vmul_1_ptr) + ((((r13_z / $(128)) % $(17)) * $(16)) + (r13_lane % $(16))), dtype=tl.float32), r13_value)
    }
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(2176)])
    tl.store($(candidate_vscatter_ptr) + r13_z, r13_value)
  }

def candidate14 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  triton {
    z = tl.arange($(2176))
    value = tl.load($(candidate_vscatter_ptr) + ((((z / $(128)) % $(17)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(2176)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_fused_router_sigmoid_bias_optimized.Kernels.candidate.surfaceBody =
  candidate0.surfaceBody ++
  candidate1.surfaceBody ++
  candidate2.surfaceBody ++
  candidate3.surfaceBody ++
  candidate4.surfaceBody ++
  candidate5.surfaceBody ++
  candidate6.surfaceBody ++
  candidate7.surfaceBody ++
  candidate8.surfaceBody ++
  candidate9.surfaceBody ++
  candidate10.surfaceBody ++
  candidate11.surfaceBody ++
  candidate12.surfaceBody ++
  candidate13.surfaceBody ++
  candidate14.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.FusedRouteBias.Optimized
