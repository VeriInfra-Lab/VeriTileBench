import bench.pretrain_kernels.tasks.local_mla_rope_fused_dq.Proofs.FP.PrefixSource
import bench.pretrain_kernels.tasks.local_mla_rope_fused.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.MLARotary.Forward
open VeriTile Triton
open VeriTile.Triton.FP.MLARotary.Prefix
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def original14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vmul_7_ptr : RegionName := "vmul_7"
  triton {
    r14_z = tl.arange($(12288))
    r14_value = (tl.load($(input0_ptr) + ((((r14_z / $(6144)) % $(2)) * $(36864)) + (((r14_z / $(512)) % $(12)) * $(3072)) + (((r14_z / $(4)) % $(128)) * $(24)) + ((r14_z % $(4)) * $(2)) + $(16)), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r14_z / $(4)) % $(128)) * $(8)) + (r14_z % $(4))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(12288)])
    tl.store($(vmul_7_ptr) + r14_z, r14_value)
  }

def original15 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vmul_8_ptr : RegionName := "vmul_8"
  triton {
    r15_z = tl.arange($(12288))
    r15_value = (tl.load($(input0_ptr) + ((((r15_z / $(6144)) % $(2)) * $(36864)) + (((r15_z / $(512)) % $(12)) * $(3072)) + (((r15_z / $(4)) % $(128)) * $(24)) + ((r15_z % $(4)) * $(2)) + $(17)), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r15_z / $(4)) % $(128)) * $(8)) + (r15_z % $(4))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(12288)])
    tl.store($(vmul_8_ptr) + r15_z, r15_value)
  }

def original16 : ComputeKernel :=
  let vmul_7_ptr : RegionName := "vmul_7"
  let vmul_8_ptr : RegionName := "vmul_8"
  let vsub_ptr : RegionName := "vsub"
  triton {
    r16_z = tl.arange($(12288))
    r16_value = (tl.load($(vmul_7_ptr) + ((((r16_z / $(6144)) % $(2)) * $(6144)) + (((r16_z / $(512)) % $(12)) * $(512)) + (((r16_z / $(4)) % $(128)) * $(4)) + (r16_z % $(4))), dtype=tl.bfloat16) - tl.load($(vmul_8_ptr) + ((((r16_z / $(6144)) % $(2)) * $(6144)) + (((r16_z / $(512)) % $(12)) * $(512)) + (((r16_z / $(4)) % $(128)) * $(4)) + (r16_z % $(4))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(12288)])
    tl.store($(vsub_ptr) + r16_z, r16_value)
  }

def original17 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r17_z = tl.arange($(12288))
    r17_value = (tl.load($(input0_ptr) + ((((r17_z / $(6144)) % $(2)) * $(36864)) + (((r17_z / $(512)) % $(12)) * $(3072)) + (((r17_z / $(4)) % $(128)) * $(24)) + ((r17_z % $(4)) * $(2)) + $(17)), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r17_z / $(4)) % $(128)) * $(8)) + (r17_z % $(4))), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(12288)])
    tl.store($(vmul_9_ptr) + r17_z, r17_value)
  }

def original18 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vmul_10_ptr : RegionName := "vmul_10"
  triton {
    r18_z = tl.arange($(12288))
    r18_value = (tl.load($(input0_ptr) + ((((r18_z / $(6144)) % $(2)) * $(36864)) + (((r18_z / $(512)) % $(12)) * $(3072)) + (((r18_z / $(4)) % $(128)) * $(24)) + ((r18_z % $(4)) * $(2)) + $(16)), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r18_z / $(4)) % $(128)) * $(8)) + (r18_z % $(4))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(12288)])
    tl.store($(vmul_10_ptr) + r18_z, r18_value)
  }

def original19 : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vmul_10_ptr : RegionName := "vmul_10"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r19_z = tl.arange($(12288))
    r19_value = (tl.load($(vmul_9_ptr) + ((((r19_z / $(6144)) % $(2)) * $(6144)) + (((r19_z / $(512)) % $(12)) * $(512)) + (((r19_z / $(4)) % $(128)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16) + tl.load($(vmul_10_ptr) + ((((r19_z / $(6144)) % $(2)) * $(6144)) + (((r19_z / $(512)) % $(12)) * $(512)) + (((r19_z / $(4)) % $(128)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(12288)])
    tl.store($(vadd_ptr) + r19_z, r19_value)
  }

def original20 : ComputeKernel :=
  let vsub_ptr : RegionName := "vsub"
  let vadd_ptr : RegionName := "vadd"
  let vcat_3_ptr : RegionName := "vcat_3"
  triton {
    r20_z = tl.arange($(24576))
    r20_value = tl.where((r20_z % $(8)) < $(4), tl.load($(vsub_ptr) + ((((r20_z / $(12288)) % $(2)) * $(6144)) + (((r20_z / $(1024)) % $(12)) * $(512)) + (((r20_z / $(8)) % $(128)) * $(4)) + (((r20_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(vadd_ptr) + ((((r20_z / $(12288)) % $(2)) * $(6144)) + (((r20_z / $(1024)) % $(12)) * $(512)) + (((r20_z / $(8)) % $(128)) * $(4)) + (((r20_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(24576)])
    tl.store($(vcat_3_ptr) + r20_z, r20_value)
  }

def original21 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vmul_11_ptr : RegionName := "vmul_11"
  triton {
    r21_z = tl.arange($(1024))
    r21_value = (tl.load($(input2_ptr) + ((((r21_z / $(512)) % $(2)) * $(1024)) + (((r21_z / $(4)) % $(128)) * $(8)) + ((r21_z % $(4)) * $(2))), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r21_z / $(4)) % $(128)) * $(8)) + (r21_z % $(4))), dtype=tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(1024)])
    tl.store($(vmul_11_ptr) + r21_z, r21_value)
  }

def original22 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vmul_12_ptr : RegionName := "vmul_12"
  triton {
    r22_z = tl.arange($(1024))
    r22_value = (tl.load($(input2_ptr) + ((((r22_z / $(512)) % $(2)) * $(1024)) + (((r22_z / $(4)) % $(128)) * $(8)) + ((r22_z % $(4)) * $(2)) + $(1)), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r22_z / $(4)) % $(128)) * $(8)) + (r22_z % $(4))), dtype=tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(1024)])
    tl.store($(vmul_12_ptr) + r22_z, r22_value)
  }

def original23 : ComputeKernel :=
  let vmul_11_ptr : RegionName := "vmul_11"
  let vmul_12_ptr : RegionName := "vmul_12"
  let vsub_1_ptr : RegionName := "vsub_1"
  triton {
    r23_z = tl.arange($(1024))
    r23_value = (tl.load($(vmul_11_ptr) + ((((r23_z / $(512)) % $(2)) * $(512)) + (((r23_z / $(4)) % $(128)) * $(4)) + (r23_z % $(4))), dtype=tl.bfloat16) - tl.load($(vmul_12_ptr) + ((((r23_z / $(512)) % $(2)) * $(512)) + (((r23_z / $(4)) % $(128)) * $(4)) + (r23_z % $(4))), dtype=tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(1024)])
    tl.store($(vsub_1_ptr) + r23_z, r23_value)
  }

def original24 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vmul_13_ptr : RegionName := "vmul_13"
  triton {
    r24_z = tl.arange($(1024))
    r24_value = (tl.load($(input2_ptr) + ((((r24_z / $(512)) % $(2)) * $(1024)) + (((r24_z / $(4)) % $(128)) * $(8)) + ((r24_z % $(4)) * $(2)) + $(1)), dtype=tl.bfloat16) * tl.load($(vto_copy_5_ptr) + ((((r24_z / $(4)) % $(128)) * $(8)) + (r24_z % $(4))), dtype=tl.bfloat16))
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(1024)])
    tl.store($(vmul_13_ptr) + r24_z, r24_value)
  }

def original25 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vmul_14_ptr : RegionName := "vmul_14"
  triton {
    r25_z = tl.arange($(1024))
    r25_value = (tl.load($(input2_ptr) + ((((r25_z / $(512)) % $(2)) * $(1024)) + (((r25_z / $(4)) % $(128)) * $(8)) + ((r25_z % $(4)) * $(2))), dtype=tl.bfloat16) * tl.load($(vto_copy_6_ptr) + ((((r25_z / $(4)) % $(128)) * $(8)) + (r25_z % $(4))), dtype=tl.bfloat16))
    r25_value = r25_value.to(tl.bfloat16)
    r25_value = tl.broadcast_to(r25_value, [$(1024)])
    tl.store($(vmul_14_ptr) + r25_z, r25_value)
  }

def original26 : ComputeKernel :=
  let vmul_13_ptr : RegionName := "vmul_13"
  let vmul_14_ptr : RegionName := "vmul_14"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r26_z = tl.arange($(1024))
    r26_value = (tl.load($(vmul_13_ptr) + ((((r26_z / $(512)) % $(2)) * $(512)) + (((r26_z / $(4)) % $(128)) * $(4)) + (r26_z % $(4))), dtype=tl.bfloat16) + tl.load($(vmul_14_ptr) + ((((r26_z / $(512)) % $(2)) * $(512)) + (((r26_z / $(4)) % $(128)) * $(4)) + (r26_z % $(4))), dtype=tl.bfloat16))
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(1024)])
    tl.store($(vadd_1_ptr) + r26_z, r26_value)
  }

def original27 : ComputeKernel :=
  let vsub_1_ptr : RegionName := "vsub_1"
  let vadd_1_ptr : RegionName := "vadd_1"
  let vcat_4_ptr : RegionName := "vcat_4"
  triton {
    r27_z = tl.arange($(2048))
    r27_value = tl.where((r27_z % $(8)) < $(4), tl.load($(vsub_1_ptr) + ((((r27_z / $(1024)) % $(2)) * $(512)) + (((r27_z / $(8)) % $(128)) * $(4)) + (((r27_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(vadd_1_ptr) + ((((r27_z / $(1024)) % $(2)) * $(512)) + (((r27_z / $(8)) % $(128)) * $(4)) + (((r27_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r27_value = r27_value.to(tl.bfloat16)
    r27_value = tl.broadcast_to(r27_value, [$(2048)])
    tl.store($(vcat_4_ptr) + r27_z, r27_value)
  }

def original28 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vcat_3_ptr : RegionName := "vcat_3"
  let vcat_5_ptr : RegionName := "vcat_5"
  triton {
    r28_z = tl.arange($(73728))
    r28_value = tl.where((r28_z % $(24)) < $(16), tl.load($(input0_ptr) + ((((r28_z / $(36864)) % $(2)) * $(36864)) + (((r28_z / $(3072)) % $(12)) * $(3072)) + (((r28_z / $(24)) % $(128)) * $(24)) + (((r28_z % $(24)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.load($(vcat_3_ptr) + ((((r28_z / $(36864)) % $(2)) * $(12288)) + (((r28_z / $(3072)) % $(12)) * $(1024)) + (((r28_z / $(24)) % $(128)) * $(8)) + (((r28_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r28_value = r28_value.to(tl.bfloat16)
    r28_value = tl.broadcast_to(r28_value, [$(73728)])
    tl.store($(vcat_5_ptr) + r28_z, r28_value)
  }

def original29 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vcat_4_ptr : RegionName := "vcat_4"
  let vcat_6_ptr : RegionName := "vcat_6"
  triton {
    r29_z = tl.arange($(73728))
    r29_value = tl.where((r29_z % $(24)) < $(16), tl.load($(input1_ptr) + ((((r29_z / $(36864)) % $(2)) * $(49152)) + (((r29_z / $(3072)) % $(12)) * $(4096)) + (((r29_z / $(24)) % $(128)) * $(32)) + (((r29_z % $(24)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(vcat_4_ptr) + ((((r29_z / $(36864)) % $(2)) * $(1024)) + (((r29_z / $(24)) % $(128)) * $(8)) + (((r29_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r29_value = r29_value.to(tl.bfloat16)
    r29_value = tl.broadcast_to(r29_value, [$(73728)])
    tl.store($(vcat_6_ptr) + r29_z, r29_value)
  }

def original30 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vcat_5_ptr : RegionName := "vcat_5"
  let vcat_6_ptr : RegionName := "vcat_6"
  let vcat_7_ptr : RegionName := "vcat_7"
  triton {
    r30_z = tl.arange($(196608))
    r30_value = tl.where((r30_z % $(64)) < $(24), tl.load($(vcat_5_ptr) + ((((r30_z / $(98304)) % $(2)) * $(36864)) + (((r30_z / $(8192)) % $(12)) * $(3072)) + (((r30_z / $(64)) % $(128)) * $(24)) + (((r30_z % $(64)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.where((r30_z % $(64)) < $(48), tl.load($(vcat_6_ptr) + ((((r30_z / $(98304)) % $(2)) * $(36864)) + (((r30_z / $(8192)) % $(12)) * $(3072)) + (((r30_z / $(64)) % $(128)) * $(24)) + (((r30_z % $(64)) - $(24)) % $(24))), dtype=tl.bfloat16), tl.load($(input1_ptr) + ((((r30_z / $(98304)) % $(2)) * $(49152)) + (((r30_z / $(8192)) % $(12)) * $(4096)) + (((r30_z / $(64)) % $(128)) * $(32)) + ((((r30_z % $(64)) - $(48)) + $(16)) % $(32))), dtype=tl.bfloat16)))
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(196608)])
    tl.store($(vcat_7_ptr) + r30_z, r30_value)
  }

def original31 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vcat_7_ptr : RegionName := "vcat_7"
  triton {
    z = tl.arange($(196608))
    value = tl.load($(vcat_7_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(8192)) % $(12)) * $(8192)) + (((z / $(64)) % $(128)) * $(64)) + (z % $(64))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(196608)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_mla_rope_fused.Kernels.original.surfaceBody =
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
  original25.surfaceBody ++
  original26.surfaceBody ++
  original27.surfaceBody ++
  original28.surfaceBody ++
  original29.surfaceBody ++
  original30.surfaceBody ++
  original31.surfaceBody := rfl

#axiomsClean original_source

def candidate14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r14_z = tl.arange($(12288))
    r14_value = (tl.load($(input0_ptr) + ((((r14_z / $(48)) % $(2)) * $(36864)) + (((r14_z / $(4)) % $(12)) * $(3072)) + (((r14_z / $(96)) % $(128)) * $(24)) + ((r14_z % $(4)) * $(2)) + $(16)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r14_z / $(96)) % $(128)) * $(8)) + (r14_z % $(4))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(12288)])
    tl.store($(candidate_vmul_5_ptr) + r14_z, r14_value)
  }

def candidate15 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r15_z = tl.arange($(12288))
    r15_value = (tl.load($(input0_ptr) + ((((r15_z / $(48)) % $(2)) * $(36864)) + (((r15_z / $(4)) % $(12)) * $(3072)) + (((r15_z / $(96)) % $(128)) * $(24)) + ((r15_z % $(4)) * $(2)) + $(17)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r15_z / $(96)) % $(128)) * $(8)) + (r15_z % $(4))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(12288)])
    tl.store($(candidate_vmul_6_ptr) + r15_z, r15_value)
  }

def candidate16 : ComputeKernel :=
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r16_z = tl.arange($(12288))
    r16_value = (tl.load($(candidate_vmul_5_ptr) + ((((r16_z / $(96)) % $(128)) * $(96)) + (((r16_z / $(48)) % $(2)) * $(48)) + (((r16_z / $(4)) % $(12)) * $(4)) + (r16_z % $(4))), dtype=tl.bfloat16) - tl.load($(candidate_vmul_6_ptr) + ((((r16_z / $(96)) % $(128)) * $(96)) + (((r16_z / $(48)) % $(2)) * $(48)) + (((r16_z / $(4)) % $(12)) * $(4)) + (r16_z % $(4))), dtype=tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(12288)])
    tl.store($(candidate_vsub_ptr) + r16_z, r16_value)
  }

def candidate17 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r17_z = tl.arange($(12288))
    r17_value = (tl.load($(input0_ptr) + ((((r17_z / $(48)) % $(2)) * $(36864)) + (((r17_z / $(4)) % $(12)) * $(3072)) + (((r17_z / $(96)) % $(128)) * $(24)) + ((r17_z % $(4)) * $(2)) + $(17)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r17_z / $(96)) % $(128)) * $(8)) + (r17_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(12288)])
    tl.store($(candidate_vmul_7_ptr) + r17_z, r17_value)
  }

def candidate18 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r18_z = tl.arange($(12288))
    r18_value = (tl.load($(input0_ptr) + ((((r18_z / $(48)) % $(2)) * $(36864)) + (((r18_z / $(4)) % $(12)) * $(3072)) + (((r18_z / $(96)) % $(128)) * $(24)) + ((r18_z % $(4)) * $(2)) + $(16)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r18_z / $(96)) % $(128)) * $(8)) + (r18_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(12288)])
    tl.store($(candidate_vmul_8_ptr) + r18_z, r18_value)
  }

def candidate19 : ComputeKernel :=
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r19_z = tl.arange($(12288))
    r19_value = (tl.load($(candidate_vmul_7_ptr) + ((((r19_z / $(96)) % $(128)) * $(96)) + (((r19_z / $(48)) % $(2)) * $(48)) + (((r19_z / $(4)) % $(12)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_8_ptr) + ((((r19_z / $(96)) % $(128)) * $(96)) + (((r19_z / $(48)) % $(2)) * $(48)) + (((r19_z / $(4)) % $(12)) * $(4)) + (r19_z % $(4))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(12288)])
    tl.store($(candidate_vadd_ptr) + r19_z, r19_value)
  }

def candidate20 : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  triton {
    r20_z = tl.arange($(24576))
    r20_value = tl.where((r20_z % $(8)) < $(4), tl.load($(candidate_vsub_ptr) + ((((r20_z / $(192)) % $(128)) * $(96)) + (((r20_z / $(96)) % $(2)) * $(48)) + (((r20_z / $(8)) % $(12)) * $(4)) + (((r20_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(candidate_vadd_ptr) + ((((r20_z / $(192)) % $(128)) * $(96)) + (((r20_z / $(96)) % $(2)) * $(48)) + (((r20_z / $(8)) % $(12)) * $(4)) + (((r20_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(24576)])
    tl.store($(candidate_vcat_2_ptr) + r20_z, r20_value)
  }

def candidate21 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vcat_2_ptr : RegionName := "candidate_vcat_2"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  triton {
    r21_z = tl.arange($(73728))
    r21_value = tl.where((r21_z % $(24)) < $(16), tl.load($(input0_ptr) + ((((r21_z / $(288)) % $(2)) * $(36864)) + (((r21_z / $(24)) % $(12)) * $(3072)) + (((r21_z / $(576)) % $(128)) * $(24)) + (((r21_z % $(24)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.load($(candidate_vcat_2_ptr) + ((((r21_z / $(576)) % $(128)) * $(192)) + (((r21_z / $(288)) % $(2)) * $(96)) + (((r21_z / $(24)) % $(12)) * $(8)) + (((r21_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(73728)])
    tl.store($(candidate_vcat_3_ptr) + r21_z, r21_value)
  }

def candidate22 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r22_z = tl.arange($(1024))
    r22_value = (tl.load($(input2_ptr) + ((((r22_z / $(4)) % $(2)) * $(1024)) + (((r22_z / $(8)) % $(128)) * $(8)) + ((r22_z % $(4)) * $(2))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r22_z / $(8)) % $(128)) * $(8)) + (r22_z % $(4))), dtype=tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(1024)])
    tl.store($(candidate_vmul_9_ptr) + r22_z, r22_value)
  }

def candidate23 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r23_z = tl.arange($(1024))
    r23_value = (tl.load($(input2_ptr) + ((((r23_z / $(4)) % $(2)) * $(1024)) + (((r23_z / $(8)) % $(128)) * $(8)) + ((r23_z % $(4)) * $(2)) + $(1)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r23_z / $(8)) % $(128)) * $(8)) + (r23_z % $(4))), dtype=tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(1024)])
    tl.store($(candidate_vmul_10_ptr) + r23_z, r23_value)
  }

def candidate24 : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r24_z = tl.arange($(1024))
    r24_value = (tl.load($(candidate_vmul_9_ptr) + ((((r24_z / $(8)) % $(128)) * $(8)) + (((r24_z / $(4)) % $(2)) * $(4)) + (r24_z % $(4))), dtype=tl.bfloat16) - tl.load($(candidate_vmul_10_ptr) + ((((r24_z / $(8)) % $(128)) * $(8)) + (((r24_z / $(4)) % $(2)) * $(4)) + (r24_z % $(4))), dtype=tl.bfloat16))
    r24_value = r24_value.to(tl.bfloat16)
    r24_value = tl.broadcast_to(r24_value, [$(1024)])
    tl.store($(candidate_vsub_1_ptr) + r24_z, r24_value)
  }

def candidate25 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  triton {
    r25_z = tl.arange($(1024))
    r25_value = (tl.load($(input2_ptr) + ((((r25_z / $(4)) % $(2)) * $(1024)) + (((r25_z / $(8)) % $(128)) * $(8)) + ((r25_z % $(4)) * $(2)) + $(1)), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_1_ptr) + ((((r25_z / $(8)) % $(128)) * $(8)) + (r25_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r25_value = r25_value.to(tl.bfloat16)
    r25_value = tl.broadcast_to(r25_value, [$(1024)])
    tl.store($(candidate_vmul_11_ptr) + r25_z, r25_value)
  }

def candidate26 : ComputeKernel :=
  let input2_ptr : RegionName := "input2"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  triton {
    r26_z = tl.arange($(1024))
    r26_value = (tl.load($(input2_ptr) + ((((r26_z / $(4)) % $(2)) * $(1024)) + (((r26_z / $(8)) % $(128)) * $(8)) + ((r26_z % $(4)) * $(2))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r26_z / $(8)) % $(128)) * $(8)) + (r26_z % $(4)) + $(4)), dtype=tl.bfloat16))
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(1024)])
    tl.store($(candidate_vmul_12_ptr) + r26_z, r26_value)
  }

def candidate27 : ComputeKernel :=
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r27_z = tl.arange($(1024))
    r27_value = (tl.load($(candidate_vmul_11_ptr) + ((((r27_z / $(8)) % $(128)) * $(8)) + (((r27_z / $(4)) % $(2)) * $(4)) + (r27_z % $(4))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_12_ptr) + ((((r27_z / $(8)) % $(128)) * $(8)) + (((r27_z / $(4)) % $(2)) * $(4)) + (r27_z % $(4))), dtype=tl.bfloat16))
    r27_value = r27_value.to(tl.bfloat16)
    r27_value = tl.broadcast_to(r27_value, [$(1024)])
    tl.store($(candidate_vadd_1_ptr) + r27_z, r27_value)
  }

def candidate28 : ComputeKernel :=
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  triton {
    r28_z = tl.arange($(2048))
    r28_value = tl.where((r28_z % $(8)) < $(4), tl.load($(candidate_vsub_1_ptr) + ((((r28_z / $(16)) % $(128)) * $(8)) + (((r28_z / $(8)) % $(2)) * $(4)) + (((r28_z % $(8)) - $(0)) % $(4))), dtype=tl.bfloat16), tl.load($(candidate_vadd_1_ptr) + ((((r28_z / $(16)) % $(128)) * $(8)) + (((r28_z / $(8)) % $(2)) * $(4)) + (((r28_z % $(8)) - $(4)) % $(4))), dtype=tl.bfloat16))
    r28_value = r28_value.to(tl.bfloat16)
    r28_value = tl.broadcast_to(r28_value, [$(2048)])
    tl.store($(candidate_vcat_4_ptr) + r28_z, r28_value)
  }

def candidate29 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vcat_4_ptr : RegionName := "candidate_vcat_4"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  triton {
    r29_z = tl.arange($(73728))
    r29_value = tl.where((r29_z % $(24)) < $(16), tl.load($(input1_ptr) + ((((r29_z / $(288)) % $(2)) * $(49152)) + (((r29_z / $(24)) % $(12)) * $(4096)) + (((r29_z / $(576)) % $(128)) * $(32)) + (((r29_z % $(24)) - $(0)) % $(32))), dtype=tl.bfloat16), tl.load($(candidate_vcat_4_ptr) + ((((r29_z / $(576)) % $(128)) * $(16)) + (((r29_z / $(288)) % $(2)) * $(8)) + (((r29_z % $(24)) - $(16)) % $(8))), dtype=tl.bfloat16))
    r29_value = r29_value.to(tl.bfloat16)
    r29_value = tl.broadcast_to(r29_value, [$(73728)])
    tl.store($(candidate_vcat_5_ptr) + r29_z, r29_value)
  }

def candidate30 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vcat_3_ptr : RegionName := "candidate_vcat_3"
  let candidate_vcat_5_ptr : RegionName := "candidate_vcat_5"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  triton {
    r30_z = tl.arange($(196608))
    r30_value = tl.where((r30_z % $(64)) < $(24), tl.load($(candidate_vcat_3_ptr) + ((((r30_z / $(1536)) % $(128)) * $(576)) + (((r30_z / $(768)) % $(2)) * $(288)) + (((r30_z / $(64)) % $(12)) * $(24)) + (((r30_z % $(64)) - $(0)) % $(24))), dtype=tl.bfloat16), tl.where((r30_z % $(64)) < $(48), tl.load($(candidate_vcat_5_ptr) + ((((r30_z / $(1536)) % $(128)) * $(576)) + (((r30_z / $(768)) % $(2)) * $(288)) + (((r30_z / $(64)) % $(12)) * $(24)) + (((r30_z % $(64)) - $(24)) % $(24))), dtype=tl.bfloat16), tl.load($(input1_ptr) + ((((r30_z / $(768)) % $(2)) * $(49152)) + (((r30_z / $(64)) % $(12)) * $(4096)) + (((r30_z / $(1536)) % $(128)) * $(32)) + ((((r30_z % $(64)) - $(48)) + $(16)) % $(32))), dtype=tl.bfloat16)))
    r30_value = r30_value.to(tl.bfloat16)
    r30_value = tl.broadcast_to(r30_value, [$(196608)])
    tl.store($(candidate_vcat_6_ptr) + r30_z, r30_value)
  }

def candidate31 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vcat_6_ptr : RegionName := "candidate_vcat_6"
  triton {
    z = tl.arange($(196608))
    value = tl.load($(candidate_vcat_6_ptr) + ((((z / $(64)) % $(128)) * $(1536)) + (((z / $(98304)) % $(2)) * $(768)) + (((z / $(8192)) % $(12)) * $(64)) + (z % $(64))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(196608)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_mla_rope_fused.Kernels.candidate.surfaceBody =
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
  candidate25.surfaceBody ++
  candidate26.surfaceBody ++
  candidate27.surfaceBody ++
  candidate28.surfaceBody ++
  candidate29.surfaceBody ++
  candidate30.surfaceBody ++
  candidate31.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.MLARotary.Forward
