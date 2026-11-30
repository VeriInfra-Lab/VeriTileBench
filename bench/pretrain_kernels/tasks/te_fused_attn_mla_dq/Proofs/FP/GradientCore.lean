import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Source
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 21000000

def gradientOriginal7 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let input3_ptr : RegionName := "input3"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(128))
    r7_lane = tl.arange($(128))
    for r7_group in range($(8)) {
      r7_left = tl.load($(input3_ptr) + (((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r7_right = tl.load($(input2_ptr) + (((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(65536)) % $(2)) * $(65536)) + ((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(16384)) % $(4)) * $(16384)) + ((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r7_value = tl.dot(r7_left, r7_right)
      r7_value = r7_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r7_group * $(16384)) + (r7_row[:, None] * $(128)) + r7_col[None, :]), r7_value)
    }
  }

def gradientOriginal8 : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r8_z = tl.arange($(131072))
    r8_value = tl.load($(vbmm_2_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(131072)])
    tl.store($(vto_copy_2_ptr) + r8_z, r8_value)
  }

def gradientOriginal9 : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  triton {
    r9_z = tl.arange($(131072))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(vsoftmax_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_row_grad = tl.load($(vto_copy_2_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_weighted = r9_row_grad * r9_row_values
    r9_dot_grad = tl.sum(r9_weighted, axis=1)
    r9_value = (tl.load($(vto_copy_2_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) - r9_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(131072)])
    tl.store($(vsoftmax_backward_data_ptr) + r9_z, r9_value)
  }

def gradientOriginal10 : ComputeKernel :=
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r10_z = tl.arange($(131072))
    r10_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r10_z / $(65536)) % $(2)) * $(65536)) + (((r10_z / $(16384)) % $(4)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32)
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(131072)])
    tl.store($(vto_copy_3_ptr) + r10_z, r10_value)
  }

def gradientOriginal11 : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r11_z = tl.arange($(131072))
    r11_value = (tl.load($(vto_copy_3_ptr) + ((((r11_z / $(65536)) % $(2)) * $(65536)) + (((r11_z / $(16384)) % $(4)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(131072)])
    tl.store($(vmul_1_ptr) + r11_z, r11_value)
  }

def gradientCandidate7 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let input3_ptr : RegionName := "input3"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(128))
    r7_lane = tl.arange($(128))
    for r7_group in range($(8)) {
      r7_left = tl.load($(input3_ptr) + (((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r7_group % $(8)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r7_right = tl.load($(input2_ptr) + (((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(65536)) % $(2)) * $(65536)) + ((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(16384)) % $(4)) * $(16384)) + ((((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r7_group % $(8)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r7_value = tl.dot(r7_left, r7_right)
      r7_value = r7_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r7_group * $(16384)) + (r7_row[:, None] * $(128)) + r7_col[None, :]), r7_value)
    }
  }

def gradientCandidate8 : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r8_z = tl.arange($(131072))
    r8_value = tl.load($(candidate_vbmm_2_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(131072)])
    tl.store($(candidate_vto_copy_3_ptr) + r8_z, r8_value)
  }

def gradientCandidate9 : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  triton {
    r9_z = tl.arange($(131072))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_row_grad = tl.load($(candidate_vto_copy_3_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_weighted = r9_row_grad * r9_row_values
    r9_dot_grad = tl.sum(r9_weighted, axis=1)
    r9_value = (tl.load($(candidate_vto_copy_3_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) - r9_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(131072)])
    tl.store($(candidate_vsoftmax_backward_data_ptr) + r9_z, r9_value)
  }

def gradientCandidate10 : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  triton {
    r10_z = tl.arange($(131072))
    r10_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r10_z / $(65536)) % $(2)) * $(65536)) + (((r10_z / $(16384)) % $(4)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(131072)])
    tl.store($(candidate_vmasked_fill_1_ptr) + r10_z, r10_value)
  }

def gradientCandidate11 : ComputeKernel :=
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r11_z = tl.arange($(131072))
    r11_value = (tl.load($(candidate_vmasked_fill_1_ptr) + ((((r11_z / $(65536)) % $(2)) * $(65536)) + (((r11_z / $(16384)) % $(4)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32) * 0.07216878364870323)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(131072)])
    tl.store($(candidate_vmul_1_ptr) + r11_z, r11_value)
  }

def gradientRegions : List RegionName := ["input0", "input1", "input2", "input3", "out", "vtriu", "vmasked_fill", "vbmm", "vmul", "vadd", "vto_copy", "vsoftmax", "vbmm_2", "vto_copy_2", "vsoftmax_backward_data", "vto_copy_3", "vmul_1", "vbmm_3", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vbmm", "candidate_vmul", "candidate_vgt", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vbmm_2", "candidate_vto_copy_3", "candidate_vsoftmax_backward_data", "candidate_vmasked_fill_1", "candidate_vmul_1", "candidate_vbmm_3", "candidate_vto_copy_4"]
def gradientBounds (r : RegionName) : Nat := if r ∈ gradientRegions then 196608 else 0

end
end VeriTile.Triton.FP.TEMlaPair.Forward
