import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCore
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Model
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 17500
set_option maxHeartbeats 9500000

def gradientOriginal8Width (n : Nat) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.load($(vbmm_2_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r8_z, r8_value)
  }

theorem gradientOriginal8_width : (gradientOriginal8Width 131072).surfaceBody = gradientOriginal8.surfaceBody := rfl

def gradientOriginal10Width (n : Nat) : ComputeKernel :=
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r10_z / $(65536)) % $(2)) * $(65536)) + (((r10_z / $(16384)) % $(4)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32)
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vto_copy_3_ptr) + r10_z, r10_value)
  }

theorem gradientOriginal10_width : (gradientOriginal10Width 131072).surfaceBody = gradientOriginal10.surfaceBody := rfl

def gradientOriginal11Width (n : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(vto_copy_3_ptr) + ((((r11_z / $(65536)) % $(2)) * $(65536)) + (((r11_z / $(16384)) % $(4)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870323, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vmul_1_ptr) + r11_z, r11_value)
  }

theorem gradientOriginal11_width : (gradientOriginal11Width 131072).surfaceBody = gradientOriginal11.surfaceBody := rfl

def gradientCandidate8Width (n : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.load($(candidate_vbmm_2_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r8_z, r8_value)
  }

theorem gradientCandidate8_width : (gradientCandidate8Width 131072).surfaceBody = gradientCandidate8.surfaceBody := rfl

def gradientCandidate10Width (n : Nat) : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.where(tl.load($(candidate_vgt_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r10_z / $(65536)) % $(2)) * $(65536)) + (((r10_z / $(16384)) % $(4)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(candidate_vmasked_fill_1_ptr) + r10_z, r10_value)
  }

theorem gradientCandidate10_width : (gradientCandidate10Width 131072).surfaceBody = gradientCandidate10.surfaceBody := rfl

def gradientCandidate11Width (n : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(candidate_vmasked_fill_1_ptr) + ((((r11_z / $(65536)) % $(2)) * $(65536)) + (((r11_z / $(16384)) % $(4)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32) * 0.07216878364870323)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vmul_1_ptr) + r11_z, r11_value)
  }

theorem gradientCandidate11_width : (gradientCandidate11Width 131072).surfaceBody = gradientCandidate11.surfaceBody := rfl

end
end VeriTile.Triton.FP.TEMlaPair.Forward
