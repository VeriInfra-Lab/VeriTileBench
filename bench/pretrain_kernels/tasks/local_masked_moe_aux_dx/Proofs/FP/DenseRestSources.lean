import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton StageSources
noncomputable section
set_option maxRecDepth 18000

def original11 : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r11_z = tl.arange($(512))
    r11_value = tl.full([], $(0), dtype=tl.int64)
    r11_value = tl.broadcast_to(r11_value, [$(512)])
    tl.store($(vto_copy_1_ptr) + r11_z, r11_value)
  }
theorem original11_source : originalStages[11]! = original11.surfaceBody := rfl

def original13 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r13_z = tl.arange($(512))
    r13_value = (tl.load($(vscatter_ptr) + ((((r13_z / $(16)) % $(32)) * $(16)) + (r13_z % $(16))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(512)])
    tl.store($(vto_copy_2_ptr) + r13_z, r13_value)
  }
theorem original13_source : originalStages[13]! = original13.surfaceBody := rfl

def original14 : ComputeKernel :=
  let vge_ptr : RegionName := "vge"
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  triton {
    r14_z = tl.arange($(32))
    r14_value = (~tl.load($(vge_ptr) + ((((r14_z / $(8)) % $(4)) * $(8)) + (r14_z % $(8))), dtype=tl.int1))
    r14_value = tl.broadcast_to(r14_value, [$(32)])
    tl.store($(vbitwise_not_ptr) + r14_z, r14_value)
  }
theorem original14_source : originalStages[14]! = original14.surfaceBody := rfl

def original15 : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  triton {
    r15_z = tl.arange($(512))
    r15_value = (tl.load($(vto_copy_2_ptr) + ((((r15_z / $(16)) % $(32)) * $(16)) + (r15_z % $(16))), dtype=tl.int1) & tl.load($(vbitwise_not_ptr) + ((r15_z / $(16)) % $(32)), dtype=tl.int1))
    r15_value = tl.broadcast_to(r15_value, [$(512)])
    tl.store($(vbitwise_and_ptr) + r15_z, r15_value)
  }
theorem original15_source : originalStages[15]! = original15.surfaceBody := rfl

def original16 : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r16_z = tl.arange($(512))
    r16_value = (tl.load($(vdiv_ptr) + ((((r16_z / $(16)) % $(32)) * $(16)) + (r16_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(vbitwise_not_ptr) + ((r16_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(512)])
    tl.store($(vmul_ptr) + r16_z, r16_value)
  }
theorem original16_source : originalStages[16]! = original16.surfaceBody := rfl

def original21 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vsum_4_ptr : RegionName := "vsum_4"
  triton {
    r21_z = tl.arange($(16))
    r21_lane = tl.arange($(32))
    r21_value = tl.sum(tl.load($(vmul_ptr) + ((r21_lane[None, :] * $(16)) + r21_z[:, None]), dtype=tl.float32), axis=1)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(16)])
    tl.store($(vsum_4_ptr) + r21_z, r21_value)
  }
theorem original21_source : originalStages[21]! = original21.surfaceBody := rfl

def original22 : ComputeKernel :=
  let vsum_2_ptr : RegionName := "vsum_2"
  let vsum_4_ptr : RegionName := "vsum_4"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r22_z = tl.arange($(16))
    r22_value = (tl.load($(vsum_4_ptr) + r22_z, dtype=tl.float32) * tl.toReal(tl.load($(vsum_2_ptr) + r22_z, dtype=tl.int64)))
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(16)])
    tl.store($(vmul_1_ptr) + r22_z, r22_value)
  }
theorem original22_source : originalStages[22]! = original22.surfaceBody := rfl

def original23 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vsum_5_ptr : RegionName := "vsum_5"
  triton {
    r23_z = tl.arange($(1))
    r23_lane = tl.arange($(16))
    r23_value = tl.sum(tl.load($(vmul_1_ptr) + r23_lane[None, :], dtype=tl.float32), axis=1)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(1)])
    tl.store($(vsum_5_ptr) + r23_z, r23_value)
  }
theorem original23_source : originalStages[23]! = original23.surfaceBody := rfl

def original24 : ComputeKernel :=
  let vclamp_min_ptr : RegionName := "vclamp_min"
  let vmul_2_ptr : RegionName := "vmul_2"
  triton {
    r24_z = tl.arange($(1))
    r24_value = (tl.load($(vclamp_min_ptr) + $(0), dtype=tl.int64) * tl.full([], $(2), dtype=tl.int64))
    r24_value = tl.broadcast_to(r24_value, [$(1)])
    tl.store($(vmul_2_ptr) + r24_z, r24_value)
  }
theorem original24_source : originalStages[24]! = original24.surfaceBody := rfl

def original25 : ComputeKernel :=
  let vclamp_min_ptr : RegionName := "vclamp_min"
  let vmul_2_ptr : RegionName := "vmul_2"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r25_z = tl.arange($(1))
    r25_value = (tl.load($(vmul_2_ptr) + $(0), dtype=tl.int64) * tl.load($(vclamp_min_ptr) + $(0), dtype=tl.int64))
    r25_value = tl.broadcast_to(r25_value, [$(1)])
    tl.store($(vmul_3_ptr) + r25_z, r25_value)
  }
theorem original25_source : originalStages[25]! = original25.surfaceBody := rfl

def original26 : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r26_z = tl.arange($(1))
    r26_value = 1.0 / tl.toReal(tl.load($(vmul_3_ptr) + $(0), dtype=tl.int64))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(1)])
    tl.store($(vreciprocal_ptr) + r26_z, r26_value)
  }
theorem original26_source : originalStages[26]! = original26.surfaceBody := rfl

def original27 : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r27_z = tl.arange($(1))
    r27_value = (tl.load($(vreciprocal_ptr) + $(0), dtype=tl.float32) * 2.08)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(1)])
    tl.store($(vmul_4_ptr) + r27_z, r27_value)
  }
theorem original27_source : originalStages[27]! = original27.surfaceBody := rfl

def original28 : ComputeKernel :=
  let vsum_5_ptr : RegionName := "vsum_5"
  let vmul_4_ptr : RegionName := "vmul_4"
  let vmul_5_ptr : RegionName := "vmul_5"
  triton {
    r28_z = tl.arange($(1))
    r28_value = (tl.load($(vsum_5_ptr) + $(0), dtype=tl.float32) * tl.load($(vmul_4_ptr) + $(0), dtype=tl.float32))
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(1)])
    tl.store($(vmul_5_ptr) + r28_z, r28_value)
  }
theorem original28_source : originalStages[28]! = original28.surfaceBody := rfl

def original29 : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vmul_6_ptr : RegionName := "vmul_6"
  triton {
    r29_z = tl.arange($(1))
    r29_value = (1.0 * tl.load($(vmul_4_ptr) + $(0), dtype=tl.float32))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(1)])
    tl.store($(vmul_6_ptr) + r29_z, r29_value)
  }
theorem original29_source : originalStages[29]! = original29.surfaceBody := rfl

def original30 : ComputeKernel :=
  let vsum_2_ptr : RegionName := "vsum_2"
  let vmul_6_ptr : RegionName := "vmul_6"
  let vmul_7_ptr : RegionName := "vmul_7"
  triton {
    r30_z = tl.arange($(16))
    r30_value = (tl.load($(vmul_6_ptr) + $(0), dtype=tl.float32) * tl.toReal(tl.load($(vsum_2_ptr) + r30_z, dtype=tl.int64)))
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(16)])
    tl.store($(vmul_7_ptr) + r30_z, r30_value)
  }
theorem original30_source : originalStages[30]! = original30.surfaceBody := rfl

def original31 : ComputeKernel :=
  let vbitwise_not_ptr : RegionName := "vbitwise_not"
  let vmul_7_ptr : RegionName := "vmul_7"
  let vmul_8_ptr : RegionName := "vmul_8"
  triton {
    r31_z = tl.arange($(512))
    r31_value = (tl.load($(vmul_7_ptr) + (r31_z % $(16)), dtype=tl.float32) * tl.where(tl.load($(vbitwise_not_ptr) + ((r31_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(512)])
    tl.store($(vmul_8_ptr) + r31_z, r31_value)
  }
theorem original31_source : originalStages[31]! = original31.surfaceBody := rfl

def original32 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_ptr : RegionName := "vadd"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  triton {
    r32_z = tl.arange($(512))
    r32_value = (tl.load($(vsigmoid_ptr) + ((((r32_z / $(16)) % $(32)) * $(16)) + (r32_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r32_z / $(16)) % $(32)), dtype=tl.float32))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(512)])
    tl.store($(vdiv_1_ptr) + r32_z, r32_value)
  }
theorem original32_source : originalStages[32]! = original32.surfaceBody := rfl

def original33 : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vdiv_1_ptr : RegionName := "vdiv_1"
  let vdiv_2_ptr : RegionName := "vdiv_2"
  triton {
    r33_z = tl.arange($(512))
    r33_value = (tl.load($(vdiv_1_ptr) + ((((r33_z / $(16)) % $(32)) * $(16)) + (r33_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r33_z / $(16)) % $(32)), dtype=tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(512)])
    tl.store($(vdiv_2_ptr) + r33_z, r33_value)
  }
theorem original33_source : originalStages[33]! = original33.surfaceBody := rfl

def original34 : ComputeKernel :=
  let vmul_8_ptr : RegionName := "vmul_8"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r34_z = tl.arange($(512))
    r34_value = -tl.load($(vmul_8_ptr) + ((((r34_z / $(16)) % $(32)) * $(16)) + (r34_z % $(16))), dtype=tl.float32)
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(512)])
    tl.store($(vneg_ptr) + r34_z, r34_value)
  }
theorem original34_source : originalStages[34]! = original34.surfaceBody := rfl

def original35 : ComputeKernel :=
  let vdiv_2_ptr : RegionName := "vdiv_2"
  let vneg_ptr : RegionName := "vneg"
  let vmul_9_ptr : RegionName := "vmul_9"
  triton {
    r35_z = tl.arange($(512))
    r35_value = (tl.load($(vneg_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) * tl.load($(vdiv_2_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(512)])
    tl.store($(vmul_9_ptr) + r35_z, r35_value)
  }
theorem original35_source : originalStages[35]! = original35.surfaceBody := rfl

def original36 : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vmul_8_ptr : RegionName := "vmul_8"
  let vdiv_3_ptr : RegionName := "vdiv_3"
  triton {
    r36_z = tl.arange($(512))
    r36_value = (tl.load($(vmul_8_ptr) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r36_z / $(16)) % $(32)), dtype=tl.float32))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(512)])
    tl.store($(vdiv_3_ptr) + r36_z, r36_value)
  }
theorem original36_source : originalStages[36]! = original36.surfaceBody := rfl

def original37 : ComputeKernel :=
  let vmul_9_ptr : RegionName := "vmul_9"
  let vsum_6_ptr : RegionName := "vsum_6"
  triton {
    r37_z = tl.arange($(32))
    r37_lane = tl.arange($(16))
    r37_value = tl.sum(tl.load($(vmul_9_ptr) + ((r37_z[:, None] * $(16)) + r37_lane[None, :]), dtype=tl.float32), axis=1)
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(32)])
    tl.store($(vsum_6_ptr) + r37_z, r37_value)
  }
theorem original37_source : originalStages[37]! = original37.surfaceBody := rfl

def original38 : ComputeKernel :=
  let vdiv_3_ptr : RegionName := "vdiv_3"
  let vsum_6_ptr : RegionName := "vsum_6"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r38_z = tl.arange($(512))
    r38_value = (tl.load($(vdiv_3_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32) + tl.load($(vsum_6_ptr) + ((r38_z / $(16)) % $(32)), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(512)])
    tl.store($(vadd_1_ptr) + r38_z, r38_value)
  }
theorem original38_source : originalStages[38]! = original38.surfaceBody := rfl

def original39 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_1_ptr : RegionName := "vadd_1"
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  triton {
    r39_z = tl.arange($(512))
    r39_value = (tl.load($(vadd_1_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) * tl.load($(vsigmoid_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(vsigmoid_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32)))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(512)])
    tl.store($(vsigmoid_backward_ptr) + r39_z, r39_value)
  }
theorem original39_source : originalStages[39]! = original39.surfaceBody := rfl

def original40 : ComputeKernel :=
  let vsigmoid_backward_ptr : RegionName := "vsigmoid_backward"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r40_z = tl.arange($(512))
    r40_value = tl.load($(vsigmoid_backward_ptr) + ((((r40_z / $(16)) % $(32)) * $(16)) + (r40_z % $(16))), dtype=tl.float32)
    r40_value = r40_value.to(tl.bfloat16)
    r40_value = tl.broadcast_to(r40_value, [$(512)])
    tl.store($(vto_copy_3_ptr) + r40_z, r40_value)
  }
theorem original40_source : originalStages[40]! = original40.surfaceBody := rfl

def original41 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    z = tl.arange($(512))
    value = tl.load($(vto_copy_3_ptr) + ((((z / $(16)) % $(32)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(512)])
    tl.store($(out_ptr) + z, value)
  }
theorem original41_source : originalStages[41]! = original41.surfaceBody := rfl

def candidate11 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r11_z = tl.arange($(512))
    r11_value = tl.full([], $(0), dtype=tl.int64)
    r11_value = tl.broadcast_to(r11_value, [$(512)])
    tl.store($(candidate_vto_copy_1_ptr) + r11_z, r11_value)
  }
theorem candidate11_source : candidateStages[11]! = candidate11.surfaceBody := rfl

def candidate13 : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r13_z = tl.arange($(512))
    r13_value = (tl.load($(candidate_vscatter_ptr) + ((((r13_z / $(16)) % $(32)) * $(16)) + (r13_z % $(16))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(512)])
    tl.store($(candidate_vto_copy_2_ptr) + r13_z, r13_value)
  }
theorem candidate13_source : candidateStages[13]! = candidate13.surfaceBody := rfl

def candidate14 : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  triton {
    r14_z = tl.arange($(32))
    r14_value = (~tl.load($(candidate_vge_ptr) + ((((r14_z / $(8)) % $(4)) * $(8)) + (r14_z % $(8))), dtype=tl.int1))
    r14_value = tl.broadcast_to(r14_value, [$(32)])
    tl.store($(candidate_vbitwise_not_ptr) + r14_z, r14_value)
  }
theorem candidate14_source : candidateStages[14]! = candidate14.surfaceBody := rfl

def candidate15 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r15_z = tl.arange($(512))
    r15_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r15_z / $(16)) % $(32)) * $(16)) + (r15_z % $(16))), dtype=tl.int1) & tl.load($(candidate_vbitwise_not_ptr) + ((r15_z / $(16)) % $(32)), dtype=tl.int1))
    r15_value = tl.broadcast_to(r15_value, [$(512)])
    tl.store($(candidate_vmul_ptr) + r15_z, r15_value)
  }
theorem candidate15_source : candidateStages[15]! = candidate15.surfaceBody := rfl

def candidate16 : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r16_z = tl.arange($(512))
    r16_value = (tl.load($(candidate_vdiv_ptr) + ((((r16_z / $(16)) % $(32)) * $(16)) + (r16_z % $(16))), dtype=tl.float32) * tl.where(tl.load($(candidate_vbitwise_not_ptr) + ((r16_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(512)])
    tl.store($(candidate_vmul_1_ptr) + r16_z, r16_value)
  }
theorem candidate16_source : candidateStages[16]! = candidate16.surfaceBody := rfl

def candidate21 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  triton {
    r24_z = tl.arange($(16))
    r24_lane = tl.arange($(32))
    r24_value = tl.sum(tl.load($(candidate_vmul_1_ptr) + ((r24_lane[None, :] * $(16)) + r24_z[:, None]), dtype=tl.float32), axis=1)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(16)])
    tl.store($(candidate_vsum_5_ptr) + r24_z, r24_value)
  }
theorem candidate21_source : candidateStages[24]! = candidate21.surfaceBody := rfl

def candidate22 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vsum_5_ptr : RegionName := "candidate_vsum_5"
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  triton {
    r25_z = tl.arange($(16))
    r25_value = (tl.load($(candidate_vsum_5_ptr) + r25_z, dtype=tl.float32) * tl.toReal(tl.load($(candidate_vsum_2_ptr) + r25_z, dtype=tl.int64)))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(16)])
    tl.store($(candidate_vmul_2_ptr) + r25_z, r25_value)
  }
theorem candidate22_source : candidateStages[25]! = candidate22.surfaceBody := rfl

def candidate23 : ComputeKernel :=
  let candidate_vmul_2_ptr : RegionName := "candidate_vmul_2"
  let candidate_vsum_6_ptr : RegionName := "candidate_vsum_6"
  triton {
    r26_z = tl.arange($(1))
    r26_lane = tl.arange($(16))
    r26_value = tl.sum(tl.load($(candidate_vmul_2_ptr) + r26_lane[None, :], dtype=tl.float32), axis=1)
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(1)])
    tl.store($(candidate_vsum_6_ptr) + r26_z, r26_value)
  }
theorem candidate23_source : candidateStages[26]! = candidate23.surfaceBody := rfl

def candidate24 : ComputeKernel :=
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r27_z = tl.arange($(1))
    r27_value = (tl.load($(candidate_vclamp_min_ptr) + $(0), dtype=tl.int64) * tl.full([], $(2), dtype=tl.int64))
    r27_value = tl.broadcast_to(r27_value, [$(1)])
    tl.store($(candidate_vmul_3_ptr) + r27_z, r27_value)
  }
theorem candidate24_source : candidateStages[27]! = candidate24.surfaceBody := rfl

def candidate25 : ComputeKernel :=
  let candidate_vclamp_min_1_ptr : RegionName := "candidate_vclamp_min_1"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r28_z = tl.arange($(1))
    r28_value = (tl.load($(candidate_vmul_3_ptr) + $(0), dtype=tl.int64) * tl.load($(candidate_vclamp_min_1_ptr) + $(0), dtype=tl.int64))
    r28_value = tl.broadcast_to(r28_value, [$(1)])
    tl.store($(candidate_vmul_4_ptr) + r28_z, r28_value)
  }
theorem candidate25_source : candidateStages[28]! = candidate25.surfaceBody := rfl

def candidate26 : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  triton {
    r29_z = tl.arange($(1))
    r29_value = 1.0 / tl.toReal(tl.load($(candidate_vmul_4_ptr) + $(0), dtype=tl.int64))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(1)])
    tl.store($(candidate_vreciprocal_ptr) + r29_z, r29_value)
  }
theorem candidate26_source : candidateStages[29]! = candidate26.surfaceBody := rfl

def candidate27 : ComputeKernel :=
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r30_z = tl.arange($(1))
    r30_value = (tl.load($(candidate_vreciprocal_ptr) + $(0), dtype=tl.float32) * 2.08)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(1)])
    tl.store($(candidate_vmul_5_ptr) + r30_z, r30_value)
  }
theorem candidate27_source : candidateStages[30]! = candidate27.surfaceBody := rfl

def candidate28 : ComputeKernel :=
  let candidate_vsum_6_ptr : RegionName := "candidate_vsum_6"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r31_z = tl.arange($(1))
    r31_value = (tl.load($(candidate_vsum_6_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vmul_5_ptr) + $(0), dtype=tl.float32))
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(1)])
    tl.store($(candidate_vmul_6_ptr) + r31_z, r31_value)
  }
theorem candidate28_source : candidateStages[31]! = candidate28.surfaceBody := rfl

def candidate29 : ComputeKernel :=
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r32_z = tl.arange($(1))
    r32_value = (1.0 * tl.load($(candidate_vmul_5_ptr) + $(0), dtype=tl.float32))
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(1)])
    tl.store($(candidate_vmul_7_ptr) + r32_z, r32_value)
  }
theorem candidate29_source : candidateStages[32]! = candidate29.surfaceBody := rfl

def candidate30 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r33_z = tl.arange($(16))
    r33_value = (tl.load($(candidate_vmul_7_ptr) + $(0), dtype=tl.float32) * tl.toReal(tl.load($(candidate_vsum_2_ptr) + r33_z, dtype=tl.int64)))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(16)])
    tl.store($(candidate_vmul_8_ptr) + r33_z, r33_value)
  }
theorem candidate30_source : candidateStages[33]! = candidate30.surfaceBody := rfl

def candidate31 : ComputeKernel :=
  let candidate_vbitwise_not_ptr : RegionName := "candidate_vbitwise_not"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r34_z = tl.arange($(512))
    r34_value = (tl.load($(candidate_vmul_8_ptr) + (r34_z % $(16)), dtype=tl.float32) * tl.where(tl.load($(candidate_vbitwise_not_ptr) + ((r34_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(512)])
    tl.store($(candidate_vmul_9_ptr) + r34_z, r34_value)
  }
theorem candidate31_source : candidateStages[34]! = candidate31.surfaceBody := rfl

def candidate32 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  triton {
    r35_z = tl.arange($(512))
    r35_value = (tl.load($(candidate_vsigmoid_ptr) + ((((r35_z / $(16)) % $(32)) * $(16)) + (r35_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r35_z / $(16)) % $(32)), dtype=tl.float32))
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(512)])
    tl.store($(candidate_vdiv_1_ptr) + r35_z, r35_value)
  }
theorem candidate32_source : candidateStages[35]! = candidate32.surfaceBody := rfl

def candidate33 : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  triton {
    r36_z = tl.arange($(512))
    r36_value = (tl.load($(candidate_vdiv_1_ptr) + ((((r36_z / $(16)) % $(32)) * $(16)) + (r36_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r36_z / $(16)) % $(32)), dtype=tl.float32))
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(512)])
    tl.store($(candidate_vdiv_2_ptr) + r36_z, r36_value)
  }
theorem candidate33_source : candidateStages[36]! = candidate33.surfaceBody := rfl

def candidate34 : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r37_z = tl.arange($(512))
    r37_value = -tl.load($(candidate_vmul_9_ptr) + ((((r37_z / $(16)) % $(32)) * $(16)) + (r37_z % $(16))), dtype=tl.float32)
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(512)])
    tl.store($(candidate_vneg_ptr) + r37_z, r37_value)
  }
theorem candidate34_source : candidateStages[37]! = candidate34.surfaceBody := rfl

def candidate35 : ComputeKernel :=
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r38_z = tl.arange($(512))
    r38_value = (tl.load($(candidate_vneg_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vdiv_2_ptr) + ((((r38_z / $(16)) % $(32)) * $(16)) + (r38_z % $(16))), dtype=tl.float32))
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(512)])
    tl.store($(candidate_vmul_10_ptr) + r38_z, r38_value)
  }
theorem candidate35_source : candidateStages[38]! = candidate35.surfaceBody := rfl

def candidate36 : ComputeKernel :=
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  triton {
    r39_z = tl.arange($(512))
    r39_value = (tl.load($(candidate_vmul_9_ptr) + ((((r39_z / $(16)) % $(32)) * $(16)) + (r39_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r39_z / $(16)) % $(32)), dtype=tl.float32))
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(512)])
    tl.store($(candidate_vdiv_3_ptr) + r39_z, r39_value)
  }
theorem candidate36_source : candidateStages[39]! = candidate36.surfaceBody := rfl

def candidate37 : ComputeKernel :=
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vsum_7_ptr : RegionName := "candidate_vsum_7"
  triton {
    r40_z = tl.arange($(32))
    r40_lane = tl.arange($(16))
    r40_value = tl.sum(tl.load($(candidate_vmul_10_ptr) + ((r40_z[:, None] * $(16)) + r40_lane[None, :]), dtype=tl.float32), axis=1)
    r40_value = r40_value.to(tl.float32)
    r40_value = tl.broadcast_to(r40_value, [$(32)])
    tl.store($(candidate_vsum_7_ptr) + r40_z, r40_value)
  }
theorem candidate37_source : candidateStages[40]! = candidate37.surfaceBody := rfl

def candidate38 : ComputeKernel :=
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  let candidate_vsum_7_ptr : RegionName := "candidate_vsum_7"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r41_z = tl.arange($(512))
    r41_value = (tl.load($(candidate_vdiv_3_ptr) + ((((r41_z / $(16)) % $(32)) * $(16)) + (r41_z % $(16))), dtype=tl.float32) + tl.load($(candidate_vsum_7_ptr) + ((r41_z / $(16)) % $(32)), dtype=tl.float32))
    r41_value = r41_value.to(tl.float32)
    r41_value = tl.broadcast_to(r41_value, [$(512)])
    tl.store($(candidate_vadd_1_ptr) + r41_z, r41_value)
  }
theorem candidate38_source : candidateStages[41]! = candidate38.surfaceBody := rfl

def candidate39 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  triton {
    r42_z = tl.arange($(512))
    r42_value = (tl.load($(candidate_vadd_1_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32) * tl.load($(candidate_vsigmoid_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32) * ($(1) - tl.load($(candidate_vsigmoid_ptr) + ((((r42_z / $(16)) % $(32)) * $(16)) + (r42_z % $(16))), dtype=tl.float32)))
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(512)])
    tl.store($(candidate_vsigmoid_backward_ptr) + r42_z, r42_value)
  }
theorem candidate39_source : candidateStages[42]! = candidate39.surfaceBody := rfl

def candidate40 : ComputeKernel :=
  let candidate_vsigmoid_backward_ptr : RegionName := "candidate_vsigmoid_backward"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r43_z = tl.arange($(512))
    r43_value = tl.load($(candidate_vsigmoid_backward_ptr) + ((((r43_z / $(16)) % $(32)) * $(16)) + (r43_z % $(16))), dtype=tl.float32)
    r43_value = r43_value.to(tl.bfloat16)
    r43_value = tl.broadcast_to(r43_value, [$(512)])
    tl.store($(candidate_vto_copy_3_ptr) + r43_z, r43_value)
  }
theorem candidate40_source : candidateStages[43]! = candidate40.surfaceBody := rfl

def candidate41 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    z = tl.arange($(512))
    value = tl.load($(candidate_vto_copy_3_ptr) + ((((z / $(16)) % $(32)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(512)])
    tl.store($(out_ptr) + z, value)
  }
theorem candidate41_source : candidateStages[44]! = candidate41.surfaceBody := rfl

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
