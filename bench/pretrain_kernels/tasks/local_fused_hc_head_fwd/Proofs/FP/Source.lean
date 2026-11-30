import bench.support.FP.DenseTile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_fused_hc_head_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.Model

namespace VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 23000000

def original0 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(32768))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(8192)) % $(4)) * $(8192)) + (r0_z % $(8192))), dtype=tl.float32) * 0.006)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(32768)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
  }

def original1 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r1_z = tl.arange($(67108864))
    r1_value = tl.load($(input0_ptr) + ((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (((((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (r1_z % $(8192))) / $(2048)) % $(4)) * $(2048)) + (((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (r1_z % $(8192))) % $(2048))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(67108864)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
  }

def original2 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r2_z = tl.arange($(67108864))
    r2_value = ((tl.load($(vto_copy_ptr) + ((((r2_z / $(33554432)) % $(2)) * $(33554432)) + (((r2_z / $(8192)) % $(4096)) * $(8192)) + (r2_z % $(8192))), dtype=tl.float32)) * (tl.load($(vto_copy_ptr) + ((((r2_z / $(33554432)) % $(2)) * $(33554432)) + (((r2_z / $(8192)) % $(4096)) * $(8192)) + (r2_z % $(8192))), dtype=tl.float32)))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(67108864)])
    tl.store($(vpow_1_ptr) + r2_z, r2_value)
  }

def original3 : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vmean_ptr : RegionName := "vmean"
  triton {
    r3_z = tl.arange($(8192))
    r3_lane = tl.arange($(8192))
    r3_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r3_z[:, None] / $(4096)) % $(2)) * $(33554432)) + ((r3_z[:, None] % $(4096)) * $(8192)) + r3_lane[None, :]), dtype=tl.float32), axis=1) / 8192.0)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(8192)])
    tl.store($(vmean_ptr) + r3_z, r3_value)
  }

def original4 : ComputeKernel :=
  let vmean_ptr : RegionName := "vmean"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r4_z = tl.arange($(8192))
    r4_value = (tl.load($(vmean_ptr) + ((((r4_z / $(4096)) % $(2)) * $(4096)) + (r4_z % $(4096))), dtype=tl.float32) + 0.000001)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(8192)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
  }

def original5 : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vrsqrt_ptr : RegionName := "vrsqrt"
  triton {
    r5_z = tl.arange($(8192))
    r5_value = tl.rsqrt(tl.load($(vadd_ptr) + ((((r5_z / $(4096)) % $(2)) * $(4096)) + (r5_z % $(4096))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(8192)])
    tl.store($(vrsqrt_ptr) + r5_z, r5_value)
  }

def original6 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmm_ptr : RegionName := "vmm"
  triton {
    r6_row = tl.arange($(8192))
    r6_col = tl.arange($(4))
    r6_lane = tl.arange($(8192))
    r6_left = tl.load($(vto_copy_ptr) + ((((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r6_row[:, None] * $(8192)) + r6_lane[None, :]) % $(8192))), dtype=tl.float32)
    r6_right = tl.load($(vmul_ptr) + (((r6_col[None, :] % $(4)) * $(8192)) + (r6_lane[:, None] % $(8192))), dtype=tl.float32)
    r6_value = tl.dot(r6_left, r6_right)
    r6_value = r6_value.to(tl.float32)
    tl.store($(vmm_ptr) + ((r6_row[:, None] * $(4)) + r6_col[None, :]), r6_value)
  }

def original7 : ComputeKernel :=
  let vrsqrt_ptr : RegionName := "vrsqrt"
  let vmm_ptr : RegionName := "vmm"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r7_z = tl.arange($(32768))
    r7_value = (tl.load($(vmm_ptr) + ((((r7_z / $(16384)) % $(2)) * $(16384)) + (((r7_z / $(4)) % $(4096)) * $(4)) + (r7_z % $(4))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r7_z / $(16384)) % $(2)) * $(4096)) + ((r7_z / $(4)) % $(4096))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(32768)])
    tl.store($(vmul_1_ptr) + r7_z, r7_value)
  }

def original8 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r8_z = tl.arange($(32768))
    r8_value = (tl.load($(vmul_1_ptr) + ((((r8_z / $(16384)) % $(2)) * $(16384)) + (((r8_z / $(4)) % $(4096)) * $(4)) + (r8_z % $(4))), dtype=tl.float32) * 0.01)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(vmul_2_ptr) + r8_z, r8_value)
  }

def original9 : ComputeKernel :=
  let vmul_2_ptr : RegionName := "vmul_2"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r9_z = tl.arange($(32768))
    r9_value = (tl.load($(vmul_2_ptr) + ((((r9_z / $(16384)) % $(2)) * $(16384)) + (((r9_z / $(4)) % $(4096)) * $(4)) + (r9_z % $(4))), dtype=tl.float32) + -1.0986122886681098)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(32768)])
    tl.store($(vadd_1_ptr) + r9_z, r9_value)
  }

def original10 : ComputeKernel :=
  let vadd_1_ptr : RegionName := "vadd_1"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  triton {
    r10_z = tl.arange($(32768))
    r10_value = tl.sigmoid(tl.load($(vadd_1_ptr) + ((((r10_z / $(16384)) % $(2)) * $(16384)) + (((r10_z / $(4)) % $(4096)) * $(4)) + (r10_z % $(4))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(32768)])
    tl.store($(vsigmoid_ptr) + r10_z, r10_value)
  }

def original11 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r11_z = tl.arange($(32768))
    r11_value = (tl.load($(vsigmoid_ptr) + ((((r11_z / $(16384)) % $(2)) * $(16384)) + (((r11_z / $(4)) % $(4096)) * $(4)) + (r11_z % $(4))), dtype=tl.float32) + 0.000001)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(32768)])
    tl.store($(vadd_2_ptr) + r11_z, r11_value)
  }

def original12 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vadd_2_ptr : RegionName := "vadd_2"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r12_z = tl.arange($(67108864))
    r12_value = (tl.load($(vadd_2_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(16384)) + (((r12_z / $(8192)) % $(4096)) * $(4)) + ((r12_z / $(2048)) % $(4))), dtype=tl.float32) * tl.load($(vto_copy_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(33554432)) + (((r12_z / $(8192)) % $(4096)) * $(8192)) + (((r12_z / $(2048)) % $(4)) * $(2048)) + (r12_z % $(2048))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(67108864)])
    tl.store($(vmul_3_ptr) + r12_z, r12_value)
  }

def original13 : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r13_z = tl.arange($(16777216))
    r13_lane = tl.arange($(4))
    r13_value = tl.sum(tl.load($(vmul_3_ptr) + ((((r13_z[:, None] / $(8388608)) % $(2)) * $(33554432)) + (((r13_z[:, None] / $(2048)) % $(4096)) * $(8192)) + (r13_lane[None, :] * $(2048)) + (r13_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(16777216)])
    tl.store($(vsum_1_ptr) + r13_z, r13_value)
  }

def original14 : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r14_z = tl.arange($(16777216))
    r14_value = tl.load($(vsum_1_ptr) + ((((r14_z / $(8388608)) % $(2)) * $(8388608)) + (((r14_z / $(2048)) % $(4096)) * $(2048)) + (r14_z % $(2048))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(16777216)])
    tl.store($(vto_copy_1_ptr) + r14_z, r14_value)
  }

def original15 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    z = tl.arange($(16777216))
    value = tl.load($(vto_copy_1_ptr) + ((((z / $(8388608)) % $(2)) * $(8388608)) + (((z / $(2048)) % $(4096)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(16777216)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source :
    VeriTile.Bench.PretrainKernels.local_fused_hc_head_fwd.Kernels.original.surfaceBody =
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
    original15.surfaceBody := rfl

#axiomsClean original_source

def candidate0 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(32768))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(8192)) % $(4)) * $(8192)) + (r0_z % $(8192))), dtype=tl.float32) * 0.006)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(32768)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate1 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r1_z = tl.arange($(67108864))
    r1_value = tl.load($(input0_ptr) + ((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (((((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (r1_z % $(8192))) / $(2048)) % $(4)) * $(2048)) + (((((r1_z / $(33554432)) % $(2)) * $(33554432)) + (((r1_z / $(8192)) % $(4096)) * $(8192)) + (r1_z % $(8192))) % $(2048))), dtype=tl.bfloat16)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(67108864)])
    tl.store($(candidate_vto_copy_ptr) + r1_z, r1_value)
  }

def candidate2 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  triton {
    r2_z = tl.arange($(67108864))
    r2_value = ((tl.load($(candidate_vto_copy_ptr) + ((((r2_z / $(33554432)) % $(2)) * $(33554432)) + (((r2_z / $(8192)) % $(4096)) * $(8192)) + (r2_z % $(8192))), dtype=tl.float32)) * (tl.load($(candidate_vto_copy_ptr) + ((((r2_z / $(33554432)) % $(2)) * $(33554432)) + (((r2_z / $(8192)) % $(4096)) * $(8192)) + (r2_z % $(8192))), dtype=tl.float32)))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(67108864)])
    tl.store($(candidate_vpow_1_ptr) + r2_z, r2_value)
  }

def candidate3 : ComputeKernel :=
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  let candidate_vmean_ptr : RegionName := "candidate_vmean"
  triton {
    r3_z = tl.arange($(8192))
    r3_lane = tl.arange($(8192))
    r3_value = (tl.sum(tl.load($(candidate_vpow_1_ptr) + ((((r3_z[:, None] / $(4096)) % $(2)) * $(33554432)) + ((r3_z[:, None] % $(4096)) * $(8192)) + r3_lane[None, :]), dtype=tl.float32), axis=1) / 8192.0)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(8192)])
    tl.store($(candidate_vmean_ptr) + r3_z, r3_value)
  }

def candidate4 : ComputeKernel :=
  let candidate_vmean_ptr : RegionName := "candidate_vmean"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r4_z = tl.arange($(8192))
    r4_value = (tl.load($(candidate_vmean_ptr) + ((((r4_z / $(4096)) % $(2)) * $(4096)) + (r4_z % $(4096))), dtype=tl.float32) + 0.000001)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(8192)])
    tl.store($(candidate_vadd_ptr) + r4_z, r4_value)
  }

def candidate5 : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  triton {
    r5_z = tl.arange($(8192))
    r5_value = tl.rsqrt(tl.load($(candidate_vadd_ptr) + ((((r5_z / $(4096)) % $(2)) * $(4096)) + (r5_z % $(4096))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(8192)])
    tl.store($(candidate_vrsqrt_ptr) + r5_z, r5_value)
  }

def candidate6 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  triton {
    r6_row = tl.arange($(8192))
    r6_col = tl.arange($(4))
    r6_lane = tl.arange($(8192))
    r6_left = tl.load($(candidate_vto_copy_ptr) + ((((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(33554432)) % $(2)) * $(33554432)) + (((((r6_row[:, None] * $(8192)) + r6_lane[None, :]) / $(8192)) % $(4096)) * $(8192)) + (((r6_row[:, None] * $(8192)) + r6_lane[None, :]) % $(8192))), dtype=tl.float32)
    r6_right = tl.load($(candidate_vmul_ptr) + (((r6_col[None, :] % $(4)) * $(8192)) + (r6_lane[:, None] % $(8192))), dtype=tl.float32)
    r6_value = tl.dot(r6_left, r6_right)
    r6_value = r6_value.to(tl.float32)
    tl.store($(candidate_vmm_ptr) + ((r6_row[:, None] * $(4)) + r6_col[None, :]), r6_value)
  }

def candidate7 : ComputeKernel :=
  let candidate_vrsqrt_ptr : RegionName := "candidate_vrsqrt"
  let candidate_vmm_ptr : RegionName := "candidate_vmm"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r7_z = tl.arange($(32768))
    r7_value = (tl.load($(candidate_vmm_ptr) + ((((r7_z / $(16384)) % $(2)) * $(16384)) + (((r7_z / $(4)) % $(4096)) * $(4)) + (r7_z % $(4))), dtype=tl.float32) * tl.load($(candidate_vrsqrt_ptr) + ((((r7_z / $(16384)) % $(2)) * $(4096)) + ((r7_z / $(4)) % $(4096))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(32768)])
    tl.store($(candidate_vmul_1_ptr) + r7_z, r7_value)
  }

def candidate8 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r8_z = tl.arange($(32768))
    r8_value = (tl.load($(candidate_vmul_1_ptr) + ((((r8_z / $(16384)) % $(2)) * $(16384)) + (((r8_z / $(4)) % $(4096)) * $(4)) + (r8_z % $(4))), dtype=tl.float32) * 0.01)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(candidate_vmul_2_ptr) + r8_z, r8_value)
  }

def candidate9 : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r9_z = tl.arange($(32768))
    r9_value = (tl.load($(candidate_vmul_2_ptr) + ((((r9_z / $(16384)) % $(2)) * $(16384)) + (((r9_z / $(4)) % $(4096)) * $(4)) + (r9_z % $(4))), dtype=tl.float32) + -1.0986122886681098)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(32768)])
    tl.store($(candidate_vadd_1_ptr) + r9_z, r9_value)
  }

def candidate10 : ComputeKernel :=
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  triton {
    r10_z = tl.arange($(32768))
    r10_value = tl.sigmoid(tl.load($(candidate_vadd_1_ptr) + ((((r10_z / $(16384)) % $(2)) * $(16384)) + (((r10_z / $(4)) % $(4096)) * $(4)) + (r10_z % $(4))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(32768)])
    tl.store($(candidate_vsigmoid_ptr) + r10_z, r10_value)
  }

def candidate11 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r11_z = tl.arange($(32768))
    r11_value = (tl.load($(candidate_vsigmoid_ptr) + ((((r11_z / $(16384)) % $(2)) * $(16384)) + (((r11_z / $(4)) % $(4096)) * $(4)) + (r11_z % $(4))), dtype=tl.float32) + 0.000001)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(32768)])
    tl.store($(candidate_vadd_2_ptr) + r11_z, r11_value)
  }

def candidate12 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r12_z = tl.arange($(67108864))
    r12_value = (tl.load($(candidate_vadd_2_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(16384)) + (((r12_z / $(8192)) % $(4096)) * $(4)) + ((r12_z / $(2048)) % $(4))), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + ((((r12_z / $(33554432)) % $(2)) * $(33554432)) + (((r12_z / $(8192)) % $(4096)) * $(8192)) + (((r12_z / $(2048)) % $(4)) * $(2048)) + (r12_z % $(2048))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(67108864)])
    tl.store($(candidate_vmul_3_ptr) + r12_z, r12_value)
  }

def candidate13 : ComputeKernel :=
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r13_z = tl.arange($(16777216))
    r13_lane = tl.arange($(4))
    r13_value = tl.sum(tl.load($(candidate_vmul_3_ptr) + ((((r13_z[:, None] / $(8388608)) % $(2)) * $(33554432)) + (((r13_z[:, None] / $(2048)) % $(4096)) * $(8192)) + (r13_lane[None, :] * $(2048)) + (r13_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(16777216)])
    tl.store($(candidate_vsum_1_ptr) + r13_z, r13_value)
  }

def candidate14 : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r14_z = tl.arange($(16777216))
    r14_value = tl.load($(candidate_vsum_1_ptr) + ((((r14_z / $(8388608)) % $(2)) * $(8388608)) + (((r14_z / $(2048)) % $(4096)) * $(2048)) + (r14_z % $(2048))), dtype=tl.float32)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(16777216)])
    tl.store($(candidate_vto_copy_1_ptr) + r14_z, r14_value)
  }

def candidate15 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    z = tl.arange($(16777216))
    value = tl.load($(candidate_vto_copy_1_ptr) + ((((z / $(8388608)) % $(2)) * $(8388608)) + (((z / $(2048)) % $(4096)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(16777216)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source :
    VeriTile.Bench.PretrainKernels.local_fused_hc_head_fwd.Kernels.candidate.surfaceBody =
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
    candidate14.surfaceBody ++
    candidate15.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.FA4NativeNorm.HCHeadFwd
