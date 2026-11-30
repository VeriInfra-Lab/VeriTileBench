import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 15000000

def oldGradientScoreGradDot : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let input2_ptr : RegionName := "input2"
  let vbmm_2_ptr : RegionName := "vbmm_2"
  triton {
    r7_row = tl.arange($(128))
    r7_col = tl.arange($(128))
    r7_lane = tl.arange($(128))
    for r7_group in range($(32)) {
      r7_left = tl.load($(input3_ptr) + (((((((r7_group % $(32)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r7_group % $(32)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(128)) % $(128)) * $(2048)) + ((((((r7_group % $(32)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) / $(16384)) % $(16)) * $(128)) + ((((r7_group % $(32)) * $(16384)) + (r7_row[:, None] * $(128)) + r7_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r7_right = tl.load($(input2_ptr) + (((((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(262144)) % $(2)) * $(131072)) + ((((((((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(262144)) % $(2)) * $(262144)) + ((((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(16384)) % $(16)) * $(16384)) + ((((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) % $(128))) / $(32768)) % $(8)) * $(16384)) + ((((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r7_group % $(32)) * $(16384)) + (r7_col[None, :] * $(128)) + r7_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r7_value = tl.dot(r7_left, r7_right)
      r7_value = r7_value.to(tl.bfloat16)
      tl.store($(vbmm_2_ptr) + ((r7_group * $(16384)) + (r7_row[:, None] * $(128)) + r7_col[None, :]), r7_value)
    }
  }

def oldGradientScoreGradWidenWidth (n : Nat) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.load($(vbmm_2_ptr) + ((((r8_z / $(262144)) % $(2)) * $(262144)) + (((r8_z / $(16384)) % $(16)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r8_z, r8_value)
  }

abbrev oldGradientScoreGradWiden := oldGradientScoreGradWidenWidth 524288

def oldGradientSoftmaxGradientWidth (n : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  triton {
    r9_z = tl.arange($(n))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(vsoftmax_ptr) + ((((r9_z[:, None] / $(262144)) % $(2)) * $(262144)) + (((r9_z[:, None] / $(16384)) % $(16)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_row_grad = tl.load($(vto_copy_2_ptr) + ((((r9_z[:, None] / $(262144)) % $(2)) * $(262144)) + (((r9_z[:, None] / $(16384)) % $(16)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_weighted = r9_row_grad * r9_row_values
    r9_dot_grad = tl.sum(r9_weighted, axis=1)
    r9_value = (tl.load($(vto_copy_2_ptr) + ((((r9_z / $(262144)) % $(2)) * $(262144)) + (((r9_z / $(16384)) % $(16)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) - r9_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r9_z / $(262144)) % $(2)) * $(262144)) + (((r9_z / $(16384)) % $(16)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vsoftmax_backward_data_ptr) + r9_z, r9_value)
  }

abbrev oldGradientSoftmaxGradient := oldGradientSoftmaxGradientWidth 524288

def oldGradientScoreGradRoundWidth (n : Nat) : ComputeKernel :=
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r10_z / $(262144)) % $(2)) * $(262144)) + (((r10_z / $(16384)) % $(16)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32)
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vto_copy_3_ptr) + r10_z, r10_value)
  }

abbrev oldGradientScoreGradRound := oldGradientScoreGradRoundWidth 524288

def oldGradientScoreGradScaleWidth (n : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(vto_copy_3_ptr) + ((((r11_z / $(262144)) % $(2)) * $(262144)) + (((r11_z / $(16384)) % $(16)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.08838834764831845, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vmul_1_ptr) + r11_z, r11_value)
  }

abbrev oldGradientScoreGradScale := oldGradientScoreGradScaleWidth 524288

def oldKeyKeyGradDot : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r12_row = tl.arange($(128))
    r12_col = tl.arange($(128))
    r12_lane = tl.arange($(128))
    for r12_group in range($(32)) {
      r12_left = tl.load($(input0_ptr) + (((((((r12_group % $(32)) * $(16384)) + (r12_lane[None, :] * $(128)) + r12_row[:, None]) / $(262144)) % $(2)) * $(262144)) + ((((((r12_group % $(32)) * $(16384)) + (r12_lane[None, :] * $(128)) + r12_row[:, None]) / $(16384)) % $(16)) * $(16384)) + ((((((r12_group % $(32)) * $(16384)) + (r12_lane[None, :] * $(128)) + r12_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(32)) * $(16384)) + (r12_lane[None, :] * $(128)) + r12_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r12_right = tl.load($(vmul_1_ptr) + (((((((r12_group % $(32)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r12_group % $(32)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(16384)) % $(16)) * $(16384)) + ((((((r12_group % $(32)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(32)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r12_group * $(16384)) + (r12_row[:, None] * $(128)) + r12_col[None, :]), r12_value)
    }
  }

def oldKeySumHeadsWidth (n : Nat) : ComputeKernel :=
  let vbmm_3_ptr : RegionName := "vbmm_3"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r13_z = tl.arange($(n))
    r13_lane = tl.arange($(2))
    r13_value = tl.sum(tl.load($(vbmm_3_ptr) + ((((r13_z[:, None] / $(131072)) % $(2)) * $(262144)) + (((r13_z[:, None] / $(16384)) % $(8)) * $(32768)) + (r13_lane[None, :] * $(16384)) + ((r13_z[:, None] % $(128)) * $(128)) + ((r13_z[:, None] / $(128)) % $(128))), dtype=tl.bfloat16), axis=1)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(n)])
    tl.store($(vsum_1_ptr) + r13_z, r13_value)
  }

abbrev oldKeySumHeads := oldKeySumHeadsWidth 262144

def oldKeyReturnWidth (n : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vsum_1_ptr) + ((((z / $(131072)) % $(2)) * $(131072)) + (((z / $(16384)) % $(8)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev oldKeyReturn := oldKeyReturnWidth 262144

def oldKeyProgram : List ComputeStmt :=
  oldForwardMask.surfaceBody ++
  oldForwardMaskValue.surfaceBody ++
  oldForwardScoreDot.surfaceBody ++
  oldForwardScale.surfaceBody ++
  oldForwardAdd.surfaceBody ++
  oldForwardWiden.surfaceBody ++
  oldForwardSoftmax.surfaceBody ++
  oldGradientScoreGradDot.surfaceBody ++
  oldGradientScoreGradWiden.surfaceBody ++
  oldGradientSoftmaxGradient.surfaceBody ++
  oldGradientScoreGradRound.surfaceBody ++
  oldGradientScoreGradScale.surfaceBody ++
  oldKeyKeyGradDot.surfaceBody ++
  oldKeySumHeads.surfaceBody ++
  oldKeyReturn.surfaceBody


def newGradientScoreGradDot : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let input2_ptr : RegionName := "input2"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r5_row = tl.arange($(128))
    r5_col = tl.arange($(128))
    r5_lane = tl.arange($(128))
    for r5_group in range($(32)) {
      r5_left = tl.load($(input3_ptr) + (((((((r5_group % $(32)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r5_group % $(32)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(128)) % $(128)) * $(2048)) + ((((((r5_group % $(32)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(16384)) % $(16)) * $(128)) + ((((r5_group % $(32)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r5_right = tl.load($(input2_ptr) + (((((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(262144)) % $(2)) * $(131072)) + ((((((((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(262144)) % $(2)) * $(262144)) + ((((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(16384)) % $(16)) * $(16384)) + ((((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) % $(128))) / $(32768)) % $(8)) * $(16384)) + ((((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r5_group % $(32)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r5_value = tl.dot(r5_left, r5_right)
      r5_value = r5_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_1_ptr) + ((r5_group * $(16384)) + (r5_row[:, None] * $(128)) + r5_col[None, :]), r5_value)
    }
  }

def newGradientScoreGradWidenWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.load($(candidate_vbmm_1_ptr) + ((((r6_z / $(262144)) % $(2)) * $(262144)) + (((r6_z / $(16384)) % $(16)) * $(16384)) + (((r6_z / $(128)) % $(128)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vto_copy_2_ptr) + r6_z, r6_value)
  }

abbrev newGradientScoreGradWiden := newGradientScoreGradWidenWidth 524288

def newGradientSoftmaxGradientWidth (n : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  triton {
    r7_z = tl.arange($(n))
    r7_lane = tl.arange($(128))
    r7_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r7_z[:, None] / $(262144)) % $(2)) * $(262144)) + (((r7_z[:, None] / $(16384)) % $(16)) * $(16384)) + (((r7_z[:, None] / $(128)) % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_row_grad = tl.load($(candidate_vto_copy_2_ptr) + ((((r7_z[:, None] / $(262144)) % $(2)) * $(262144)) + (((r7_z[:, None] / $(16384)) % $(16)) * $(16384)) + (((r7_z[:, None] / $(128)) % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_weighted = r7_row_grad * r7_row_values
    r7_dot_grad = tl.sum(r7_weighted, axis=1)
    r7_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(16384)) % $(16)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32) - r7_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(16384)) % $(16)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(candidate_vsoftmax_backward_data_ptr) + r7_z, r7_value)
  }

abbrev newGradientSoftmaxGradient := newGradientSoftmaxGradientWidth 524288

def newGradientMaskGradientWidth (n : Nat) : ComputeKernel :=
  let candidate_vtriu_ptr : RegionName := "candidate_vtriu"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.where(tl.load($(candidate_vtriu_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r8_z / $(262144)) % $(2)) * $(262144)) + (((r8_z / $(16384)) % $(16)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(candidate_vmasked_fill_1_ptr) + r8_z, r8_value)
  }

abbrev newGradientMaskGradient := newGradientMaskGradientWidth 524288

def newGradientScoreGradRoundWidth (n : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r9_z = tl.arange($(n))
    r9_value = tl.load($(candidate_vmasked_fill_1_ptr) + ((((r9_z / $(262144)) % $(2)) * $(262144)) + (((r9_z / $(16384)) % $(16)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r9_z, r9_value)
  }

abbrev newGradientScoreGradRound := newGradientScoreGradRoundWidth 524288

def newKeyKeyGradDot : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r10_row = tl.arange($(128))
    r10_col = tl.arange($(128))
    r10_lane = tl.arange($(128))
    for r10_group in range($(32)) {
      r10_left = tl.load($(input0_ptr) + (((((((r10_group % $(32)) * $(16384)) + (r10_lane[None, :] * $(128)) + r10_row[:, None]) / $(262144)) % $(2)) * $(262144)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[None, :] * $(128)) + r10_row[:, None]) / $(16384)) % $(16)) * $(16384)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[None, :] * $(128)) + r10_row[:, None]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(32)) * $(16384)) + (r10_lane[None, :] * $(128)) + r10_row[:, None]) % $(128))), dtype=tl.bfloat16)
      r10_right = tl.load($(candidate_vto_copy_3_ptr) + (((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(16384)) % $(16)) * $(16384)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_value = tl.dot(r10_left, r10_right)
      r10_value = r10_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r10_group * $(16384)) + (r10_row[:, None] * $(128)) + r10_col[None, :]), r10_value)
    }
  }

def newKeyKeyGradScaleWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(candidate_vbmm_2_ptr) + ((((r11_z / $(16384)) % $(32)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.08838834764831845, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r11_z, r11_value)
  }

abbrev newKeyKeyGradScale := newKeyKeyGradScaleWidth 524288

def newKeySumHeadsWidth (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r12_z = tl.arange($(n))
    r12_lane = tl.arange($(2))
    r12_value = tl.sum(tl.load($(candidate_vmul_ptr) + ((((r12_z[:, None] / $(131072)) % $(2)) * $(262144)) + (((r12_z[:, None] / $(16384)) % $(8)) * $(32768)) + (r12_lane[None, :] * $(16384)) + ((r12_z[:, None] % $(128)) * $(128)) + ((r12_z[:, None] / $(128)) % $(128))), dtype=tl.bfloat16), axis=1)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(n)])
    tl.store($(candidate_vsum_1_ptr) + r12_z, r12_value)
  }

abbrev newKeySumHeads := newKeySumHeadsWidth 262144

def newKeyReturnWidth (n : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vsum_1_ptr) + ((((z / $(131072)) % $(2)) * $(131072)) + (((z / $(16384)) % $(8)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev newKeyReturn := newKeyReturnWidth 262144

def newKeyProgram : List ComputeStmt :=
  newForwardScoreDot.surfaceBody ++
  newForwardWiden.surfaceBody ++
  newForwardMask.surfaceBody ++
  newForwardFill.surfaceBody ++
  newForwardSoftmax.surfaceBody ++
  newGradientScoreGradDot.surfaceBody ++
  newGradientScoreGradWiden.surfaceBody ++
  newGradientSoftmaxGradient.surfaceBody ++
  newGradientMaskGradient.surfaceBody ++
  newGradientScoreGradRound.surfaceBody ++
  newKeyKeyGradDot.surfaceBody ++
  newKeyKeyGradScale.surfaceBody ++
  newKeySumHeads.surfaceBody ++
  newKeyReturn.surfaceBody


def oldQueryQueryGradDot : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let input1_ptr : RegionName := "input1"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r12_row = tl.arange($(128))
    r12_col = tl.arange($(128))
    r12_lane = tl.arange($(128))
    for r12_group in range($(32)) {
      r12_left = tl.load($(vmul_1_ptr) + (((((((r12_group % $(32)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r12_group % $(32)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(16384)) % $(16)) * $(16384)) + ((((((r12_group % $(32)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(32)) * $(16384)) + (r12_row[:, None] * $(128)) + r12_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r12_right = tl.load($(input1_ptr) + (((((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(262144)) % $(2)) * $(131072)) + ((((((((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(262144)) % $(2)) * $(262144)) + ((((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(16384)) % $(16)) * $(16384)) + (((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) % $(128)) * $(128)) + (((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(128)) % $(128))) / $(32768)) % $(8)) * $(16384)) + (((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) % $(128)) * $(128)) + (((((r12_group % $(32)) * $(16384)) + (r12_col[None, :] * $(128)) + r12_lane[:, None]) / $(128)) % $(128))), dtype=tl.bfloat16)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r12_group * $(16384)) + (r12_row[:, None] * $(128)) + r12_col[None, :]), r12_value)
    }
  }

def oldQueryReturnWidth (n : Nat) : ComputeKernel :=
  let vbmm_3_ptr : RegionName := "vbmm_3"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(16384)) % $(16)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev oldQueryReturn := oldQueryReturnWidth 524288

def oldQueryProgram : List ComputeStmt :=
  oldForwardMask.surfaceBody ++
  oldForwardMaskValue.surfaceBody ++
  oldForwardScoreDot.surfaceBody ++
  oldForwardScale.surfaceBody ++
  oldForwardAdd.surfaceBody ++
  oldForwardWiden.surfaceBody ++
  oldForwardSoftmax.surfaceBody ++
  oldGradientScoreGradDot.surfaceBody ++
  oldGradientScoreGradWiden.surfaceBody ++
  oldGradientSoftmaxGradient.surfaceBody ++
  oldGradientScoreGradRound.surfaceBody ++
  oldGradientScoreGradScale.surfaceBody ++
  oldQueryQueryGradDot.surfaceBody ++
  oldQueryReturn.surfaceBody


def newQueryQueryGradDot : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let input1_ptr : RegionName := "input1"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r10_row = tl.arange($(128))
    r10_col = tl.arange($(128))
    r10_lane = tl.arange($(128))
    for r10_group in range($(32)) {
      r10_left = tl.load($(candidate_vto_copy_3_ptr) + (((((((r10_group % $(32)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r10_group % $(32)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(16384)) % $(16)) * $(16384)) + ((((((r10_group % $(32)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(32)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_right = tl.load($(input1_ptr) + (((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(262144)) % $(2)) * $(131072)) + ((((((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(262144)) % $(2)) * $(262144)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(16384)) % $(16)) * $(16384)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) % $(128))) / $(32768)) % $(8)) * $(16384)) + ((((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(32)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_value = tl.dot(r10_left, r10_right)
      r10_value = r10_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r10_group * $(16384)) + (r10_row[:, None] * $(128)) + r10_col[None, :]), r10_value)
    }
  }

def newQueryQueryGradScaleWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(candidate_vbmm_2_ptr) + ((((r11_z / $(16384)) % $(32)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.08838834764831845, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r11_z, r11_value)
  }

abbrev newQueryQueryGradScale := newQueryQueryGradScaleWidth 524288

def newQueryReturnWidth (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vmul_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(16384)) % $(16)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev newQueryReturn := newQueryReturnWidth 524288

def newQueryProgram : List ComputeStmt :=
  newForwardScoreDot.surfaceBody ++
  newForwardWiden.surfaceBody ++
  newForwardMask.surfaceBody ++
  newForwardFill.surfaceBody ++
  newForwardSoftmax.surfaceBody ++
  newGradientScoreGradDot.surfaceBody ++
  newGradientScoreGradWiden.surfaceBody ++
  newGradientSoftmaxGradient.surfaceBody ++
  newGradientMaskGradient.surfaceBody ++
  newGradientScoreGradRound.surfaceBody ++
  newQueryQueryGradDot.surfaceBody ++
  newQueryQueryGradScale.surfaceBody ++
  newQueryReturn.surfaceBody


end
end VeriTile.Triton.FP.BaddbmmMask
