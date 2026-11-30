import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCore
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Kernels
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 21000000

def queryOriginal12 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r12_row = tl.arange($(128))
    r12_col = tl.arange($(192))
    r12_lane = tl.arange($(128))
    for r12_group in range($(8)) {
      r12_left = tl.load($(vmul_1_ptr) + (((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r12_right = tl.load($(input1_ptr) + (((((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(98304)) % $(2)) * $(98304)) + ((((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(24576)) % $(4)) * $(24576)) + (((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) % $(128)) * $(192)) + (((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(128)) % $(192))), dtype=tl.bfloat16)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r12_group * $(24576)) + (r12_row[:, None] * $(192)) + r12_col[None, :]), r12_value)
    }
  }

def queryOriginal13 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    z = tl.arange($(196608))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(196608)])
    tl.store($(out_ptr) + z, value)
  }

theorem query_original_source :
    VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dq.Kernels.original.surfaceBody =
    original0.surfaceBody ++
    original1.surfaceBody ++
    original2.surfaceBody ++
    original3.surfaceBody ++
    original4.surfaceBody ++
    original5.surfaceBody ++
    original6.surfaceBody ++
    gradientOriginal7.surfaceBody ++
    gradientOriginal8.surfaceBody ++
    gradientOriginal9.surfaceBody ++
    gradientOriginal10.surfaceBody ++
    gradientOriginal11.surfaceBody ++
    queryOriginal12.surfaceBody ++
    queryOriginal13.surfaceBody := rfl

#axiomsClean query_original_source

def queryCandidate12 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  triton {
    r12_row = tl.arange($(128))
    r12_col = tl.arange($(192))
    r12_lane = tl.arange($(128))
    for r12_group in range($(8)) {
      r12_left = tl.load($(candidate_vmul_1_ptr) + (((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(8)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) % $(128))), dtype=tl.float32)
      r12_right = tl.load($(candidate_vto_copy_1_ptr) + (((((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(98304)) % $(2)) * $(98304)) + ((((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(24576)) % $(4)) * $(24576)) + (((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) % $(128)) * $(192)) + (((((r12_group % $(8)) * $(24576)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(128)) % $(192))), dtype=tl.float32)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.float32)
      tl.store($(candidate_vbmm_3_ptr) + ((r12_group * $(24576)) + (r12_row[:, None] * $(192)) + r12_col[None, :]), r12_value)
    }
  }

def queryCandidate13 : ComputeKernel :=
  let candidate_vbmm_3_ptr : RegionName := "candidate_vbmm_3"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r13_z = tl.arange($(196608))
    r13_value = tl.load($(candidate_vbmm_3_ptr) + ((((r13_z / $(98304)) % $(2)) * $(98304)) + (((r13_z / $(24576)) % $(4)) * $(24576)) + (((r13_z / $(192)) % $(128)) * $(192)) + (r13_z % $(192))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(196608)])
    tl.store($(candidate_vto_copy_4_ptr) + r13_z, r13_value)
  }

def queryCandidate14 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    z = tl.arange($(196608))
    value = tl.load($(candidate_vto_copy_4_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(196608)])
    tl.store($(out_ptr) + z, value)
  }

theorem query_candidate_source :
    VeriTile.Bench.PretrainKernels.te_fused_attn_mla_dq.Kernels.candidate.surfaceBody =
    candidate0.surfaceBody ++
    candidate1.surfaceBody ++
    candidate2.surfaceBody ++
    candidate3.surfaceBody ++
    candidate4.surfaceBody ++
    candidate5.surfaceBody ++
    candidate6.surfaceBody ++
    gradientCandidate7.surfaceBody ++
    gradientCandidate8.surfaceBody ++
    gradientCandidate9.surfaceBody ++
    gradientCandidate10.surfaceBody ++
    gradientCandidate11.surfaceBody ++
    queryCandidate12.surfaceBody ++
    queryCandidate13.surfaceBody ++
    queryCandidate14.surfaceBody := rfl

#axiomsClean query_candidate_source

end
end VeriTile.Triton.FP.TEMlaPair.Forward
