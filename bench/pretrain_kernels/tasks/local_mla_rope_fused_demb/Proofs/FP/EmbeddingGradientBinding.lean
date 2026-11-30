import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.MLARotary.EmbeddingGradient
open VeriTile Triton
open VeriTile.Triton.FP.MLARotary.Prefix
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def original14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r14_z = tl.arange($(2048))
    r14_lane = tl.arange($(12))
    r14_value = tl.sum(tl.load($(input0_ptr) + ((((r14_z[:, None] / $(1024)) % $(2)) * $(98304)) + (r14_lane[None, :] * $(8192)) + (((r14_z[:, None] / $(8)) % $(128)) * $(64)) + (r14_z[:, None] % $(8)) + $(40)), dtype=tl.bfloat16), axis=1)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(2048)])
    tl.store($(vsum_1_ptr) + r14_z, r14_value)
  }

def original15 : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_15_ptr : RegionName := "vmul_15"
  triton {
    r15_z = tl.arange($(1024))
    r15_value = (tl.load($(vsum_1_ptr) + ((((r15_z / $(512)) % $(2)) * $(1024)) + (((r15_z / $(4)) % $(128)) * $(8)) + (r15_z % $(4)) + $(4)), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r15_z / $(4)) % $(128)) * $(8)) + (r15_z % $(4))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(1024)])
    tl.store($(vmul_15_ptr) + r15_z, r15_value)
  }

def original16 : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_16_ptr : RegionName := "vmul_16"
  triton {
    r16_z = tl.arange($(1024))
    r16_value = (tl.load($(vsum_1_ptr) + ((((r16_z / $(512)) % $(2)) * $(1024)) + (((r16_z / $(4)) % $(128)) * $(8)) + (r16_z % $(4)) + $(4)), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r16_z / $(4)) % $(128)) * $(8)) + (r16_z % $(4))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(1024)])
    tl.store($(vmul_16_ptr) + r16_z, r16_value)
  }

def original17 : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r17_z = tl.arange($(1024))
    r17_value = -tl.load($(vsum_1_ptr) + ((((r17_z / $(512)) % $(2)) * $(1024)) + (((r17_z / $(4)) % $(128)) * $(8)) + (r17_z % $(4))), dtype=tl.bfloat16)
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(1024)])
    tl.store($(vneg_ptr) + r17_z, r17_value)
  }

def original18 : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vneg_ptr : RegionName := "vneg"
  let vmul_17_ptr : RegionName := "vmul_17"
  triton {
    r18_z = tl.arange($(1024))
    r18_value = (tl.load($(vneg_ptr) + ((((r18_z / $(512)) % $(2)) * $(512)) + (((r18_z / $(4)) % $(128)) * $(4)) + (r18_z % $(4))), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r18_z / $(4)) % $(128)) * $(8)) + (r18_z % $(4))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(1024)])
    tl.store($(vmul_17_ptr) + r18_z, r18_value)
  }

def original19 : ComputeKernel :=
  let vmul_16_ptr : RegionName := "vmul_16"
  let vmul_17_ptr : RegionName := "vmul_17"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r19_z = tl.arange($(1024))
    r19_value = (tl.load($(vmul_16_ptr) + ((((r19_z / $(512)) % $(2)) * $(512)) + (((r19_z / $(4)) % $(128)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16) + tl.load($(vmul_17_ptr) + ((((r19_z / $(512)) % $(2)) * $(512)) + (((r19_z / $(4)) % $(128)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(1024)])
    tl.store($(vadd_2_ptr) + r19_z, r19_value)
  }

def original20 : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vmul_18_ptr : RegionName := "vmul_18"
  triton {
    r20_z = tl.arange($(1024))
    r20_value = (tl.load($(vsum_1_ptr) + ((((r20_z / $(512)) % $(2)) * $(1024)) + (((r20_z / $(4)) % $(128)) * $(8)) + (r20_z % $(4))), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r20_z / $(4)) % $(128)) * $(8)) + (r20_z % $(4))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(1024)])
    tl.store($(vmul_18_ptr) + r20_z, r20_value)
  }

def original21 : ComputeKernel :=
  let vmul_15_ptr : RegionName := "vmul_15"
  let vmul_18_ptr : RegionName := "vmul_18"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r21_z = tl.arange($(1024))
    r21_value = (tl.load($(vmul_15_ptr) + ((((r21_z / $(512)) % $(2)) * $(512)) + (((r21_z / $(4)) % $(128)) * $(4)) + (r21_z % $(4))), dtype=tl.bfloat16) + tl.load($(vmul_18_ptr) + ((((r21_z / $(512)) % $(2)) * $(512)) + (((r21_z / $(4)) % $(128)) * $(4)) + (r21_z % $(4))), dtype=tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(1024)])
    tl.store($(vadd_3_ptr) + r21_z, r21_value)
  }

def original22 : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r22_z = tl.arange($(2048))
    r22_value = tl.where((((r22_z % $(8)) >= $(1)) & ((r22_z % $(8)) < $(8)) & (((r22_z % $(8)) - $(1)) % $(2) == $(0))), tl.load($(vadd_2_ptr) + ((((r22_z / $(1024)) % $(2)) * $(512)) + (((r22_z / $(8)) % $(128)) * $(4)) + ((((r22_z % $(8)) - $(1)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(2048)])
    tl.store($(vslice_backward_ptr) + r22_z, r22_value)
  }

def original23 : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r23_z = tl.arange($(2048))
    r23_value = tl.where((((r23_z % $(8)) >= $(0)) & ((r23_z % $(8)) < $(8)) & (((r23_z % $(8)) - $(0)) % $(2) == $(0))), tl.load($(vadd_3_ptr) + ((((r23_z / $(1024)) % $(2)) * $(512)) + (((r23_z / $(8)) % $(128)) * $(4)) + ((((r23_z % $(8)) - $(0)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(2048)])
    tl.store($(vslice_backward_1_ptr) + r23_z, r23_value)
  }

def original24 : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r24_z = tl.arange($(2048))
    r24_value = (tl.load($(vslice_backward_ptr) + ((((r24_z / $(1024)) % $(2)) * $(1024)) + (((r24_z / $(8)) % $(128)) * $(8)) + (r24_z % $(8))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r24_z / $(1024)) % $(2)) * $(1024)) + (((r24_z / $(8)) % $(128)) * $(8)) + (r24_z % $(8))), dtype=tl.bfloat16))
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(2048)])
    tl.store($(vadd_4_ptr) + r24_z, r24_value)
  }

def original25 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(vadd_4_ptr) + ((((z / $(1024)) % $(2)) * $(1024)) + (((z / $(8)) % $(128)) * $(8)) + (z % $(8))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.Kernels.original.surfaceBody =
  (prefixOriginal) ++
  original14.surfaceBody ++
  original15.surfaceBody ++
  original16.surfaceBody ++
  original17.surfaceBody ++
  original18.surfaceBody ++
  original19.surfaceBody ++
  original20.surfaceBody ++
  original21.surfaceBody ++
  original22.surfaceBody ++
  original23.surfaceBody ++
  original24.surfaceBody ++
  original25.surfaceBody := rfl

#axiomsClean original_source

def candidate14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r14_z = tl.arange($(2048))
    r14_lane = tl.arange($(12))
    r14_value = tl.sum(tl.load($(input0_ptr) + ((((r14_z[:, None] / $(8)) % $(2)) * $(98304)) + (r14_lane[None, :] * $(8192)) + (((r14_z[:, None] / $(16)) % $(128)) * $(64)) + (r14_z[:, None] % $(8)) + $(40)), dtype=tl.bfloat16), axis=1)
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(2048)])
    tl.store($(candidate_vsum_1_ptr) + r14_z, r14_value)
  }

def candidate15 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  triton {
    r15_z = tl.arange($(1024))
    r15_value = (tl.load($(candidate_vsum_1_ptr) + ((((r15_z / $(8)) % $(128)) * $(16)) + (((r15_z / $(4)) % $(2)) * $(8)) + (r15_z % $(4)) + $(4)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r15_z / $(8)) % $(128)) * $(8)) + (r15_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(1024)])
    tl.store($(candidate_vmul_13_ptr) + r15_z, r15_value)
  }

def candidate16 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  triton {
    r16_z = tl.arange($(1024))
    r16_value = (tl.load($(candidate_vsum_1_ptr) + ((((r16_z / $(8)) % $(128)) * $(16)) + (((r16_z / $(4)) % $(2)) * $(8)) + (r16_z % $(4)) + $(4)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r16_z / $(8)) % $(128)) * $(8)) + (r16_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(1024)])
    tl.store($(candidate_vmul_14_ptr) + r16_z, r16_value)
  }

def candidate17 : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r17_z = tl.arange($(1024))
    r17_value = -tl.load($(candidate_vsum_1_ptr) + ((((r17_z / $(8)) % $(128)) * $(16)) + (((r17_z / $(4)) % $(2)) * $(8)) + (r17_z % $(4))), dtype=tl.bfloat16)
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(1024)])
    tl.store($(candidate_vneg_ptr) + r17_z, r17_value)
  }

def candidate18 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  triton {
    r18_z = tl.arange($(1024))
    r18_value = (tl.load($(candidate_vneg_ptr) + ((((r18_z / $(8)) % $(128)) * $(8)) + (((r18_z / $(4)) % $(2)) * $(4)) + (r18_z % $(4))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r18_z / $(8)) % $(128)) * $(8)) + (r18_z % $(4))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(1024)])
    tl.store($(candidate_vmul_15_ptr) + r18_z, r18_value)
  }

def candidate19 : ComputeKernel :=
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r19_z = tl.arange($(1024))
    r19_value = (tl.load($(candidate_vmul_14_ptr) + ((((r19_z / $(8)) % $(128)) * $(8)) + (((r19_z / $(4)) % $(2)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_15_ptr) + ((((r19_z / $(8)) % $(128)) * $(8)) + (((r19_z / $(4)) % $(2)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(1024)])
    tl.store($(candidate_vadd_2_ptr) + r19_z, r19_value)
  }

def candidate20 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  triton {
    r20_z = tl.arange($(1024))
    r20_value = (tl.load($(candidate_vsum_1_ptr) + ((((r20_z / $(8)) % $(128)) * $(16)) + (((r20_z / $(4)) % $(2)) * $(8)) + (r20_z % $(4))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r20_z / $(8)) % $(128)) * $(8)) + (r20_z % $(4))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(1024)])
    tl.store($(candidate_vmul_16_ptr) + r20_z, r20_value)
  }

def candidate21 : ComputeKernel :=
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r21_z = tl.arange($(1024))
    r21_value = (tl.load($(candidate_vmul_13_ptr) + ((((r21_z / $(8)) % $(128)) * $(8)) + (((r21_z / $(4)) % $(2)) * $(4)) + (r21_z % $(4))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_16_ptr) + ((((r21_z / $(8)) % $(128)) * $(8)) + (((r21_z / $(4)) % $(2)) * $(4)) + (r21_z % $(4))), dtype=tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(1024)])
    tl.store($(candidate_vadd_3_ptr) + r21_z, r21_value)
  }

def candidate22 : ComputeKernel :=
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r22_z = tl.arange($(2048))
    r22_value = tl.where((((r22_z % $(8)) >= $(1)) & ((r22_z % $(8)) < $(8)) & (((r22_z % $(8)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vadd_2_ptr) + ((((r22_z / $(16)) % $(128)) * $(8)) + (((r22_z / $(8)) % $(2)) * $(4)) + ((((r22_z % $(8)) - $(1)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(2048)])
    tl.store($(candidate_vslice_backward_ptr) + r22_z, r22_value)
  }

def candidate23 : ComputeKernel :=
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r23_z = tl.arange($(2048))
    r23_value = tl.where((((r23_z % $(8)) >= $(0)) & ((r23_z % $(8)) < $(8)) & (((r23_z % $(8)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vadd_3_ptr) + ((((r23_z / $(16)) % $(128)) * $(8)) + (((r23_z / $(8)) % $(2)) * $(4)) + ((((r23_z % $(8)) - $(0)) / $(2)) % $(4))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(2048)])
    tl.store($(candidate_vslice_backward_1_ptr) + r23_z, r23_value)
  }

def candidate24 : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  triton {
    r24_z = tl.arange($(2048))
    r24_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r24_z / $(16)) % $(128)) * $(16)) + (((r24_z / $(8)) % $(2)) * $(8)) + (r24_z % $(8))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r24_z / $(16)) % $(128)) * $(16)) + (((r24_z / $(8)) % $(2)) * $(8)) + (r24_z % $(8))), dtype=tl.bfloat16))
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(2048)])
    tl.store($(candidate_vadd_4_ptr) + r24_z, r24_value)
  }

def candidate25 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  triton {
    z = tl.arange($(2048))
    value = tl.load($(candidate_vadd_4_ptr) + ((((z / $(8)) % $(128)) * $(16)) + (((z / $(1024)) % $(2)) * $(8)) + (z % $(8))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_mla_rope_fused_demb.Kernels.candidate.surfaceBody =
  (prefixCandidate) ++
  candidate14.surfaceBody ++
  candidate15.surfaceBody ++
  candidate16.surfaceBody ++
  candidate17.surfaceBody ++
  candidate18.surfaceBody ++
  candidate19.surfaceBody ++
  candidate20.surfaceBody ++
  candidate21.surfaceBody ++
  candidate22.surfaceBody ++
  candidate23.surfaceBody ++
  candidate24.surfaceBody ++
  candidate25.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.MLARotary.EmbeddingGradient
