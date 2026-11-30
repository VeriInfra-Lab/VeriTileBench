import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Kernels

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def oldMlaKeyScoreGradDot : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let input2_ptr : RegionName := "input2"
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

def oldMlaKeyScoreGradWidenWidth (n : Nat) : ComputeKernel :=
  let vbmm_2_ptr : RegionName := "vbmm_2"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.load($(vbmm_2_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.bfloat16)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r8_z, r8_value)
  }

abbrev oldMlaKeyScoreGradWiden := oldMlaKeyScoreGradWidenWidth 131072

def oldMlaKeySoftmaxGradientWidth (n : Nat) : ComputeKernel :=
  let vsoftmax_ptr : RegionName := "vsoftmax"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  triton {
    r9_z = tl.arange($(n))
    r9_lane = tl.arange($(128))
    r9_row_values = tl.load($(vsoftmax_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_row_grad = tl.load($(vto_copy_2_ptr) + ((((r9_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r9_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r9_z[:, None] / $(128)) % $(128)) * $(128)) + (r9_lane[None, :] % $(128))), dtype=tl.float32)
    r9_weighted = r9_row_grad * r9_row_values
    r9_dot_grad = tl.sum(r9_weighted, axis=1)
    r9_value = (tl.load($(vto_copy_2_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) - r9_dot_grad) * tl.load($(vsoftmax_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vsoftmax_backward_data_ptr) + r9_z, r9_value)
  }

abbrev oldMlaKeySoftmaxGradient := oldMlaKeySoftmaxGradientWidth 131072

def oldMlaKeyScoreGradRoundWidth (n : Nat) : ComputeKernel :=
  let vsoftmax_backward_data_ptr : RegionName := "vsoftmax_backward_data"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.load($(vsoftmax_backward_data_ptr) + ((((r10_z / $(65536)) % $(2)) * $(65536)) + (((r10_z / $(16384)) % $(4)) * $(16384)) + (((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32)
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vto_copy_3_ptr) + r10_z, r10_value)
  }

abbrev oldMlaKeyScoreGradRound := oldMlaKeyScoreGradRoundWidth 131072

def oldMlaKeyScoreGradScaleWidth (n : Nat) : ComputeKernel :=
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(vto_copy_3_ptr) + ((((r11_z / $(65536)) % $(2)) * $(65536)) + (((r11_z / $(16384)) % $(4)) * $(16384)) + (((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870322, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vmul_1_ptr) + r11_z, r11_value)
  }

abbrev oldMlaKeyScoreGradScale := oldMlaKeyScoreGradScaleWidth 131072

def oldMlaKeyKeyGradDot : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vbmm_3_ptr : RegionName := "vbmm_3"
  triton {
    r12_row = tl.arange($(192))
    r12_col = tl.arange($(128))
    r12_lane = tl.arange($(128))
    for r12_group in range($(8)) {
      r12_left = tl.load($(input0_ptr) + (((((((r12_group % $(8)) * $(24576)) + (r12_lane[None, :] * $(192)) + r12_row[:, None]) / $(98304)) % $(2)) * $(98304)) + ((((((r12_group % $(8)) * $(24576)) + (r12_lane[None, :] * $(192)) + r12_row[:, None]) / $(24576)) % $(4)) * $(24576)) + ((((((r12_group % $(8)) * $(24576)) + (r12_lane[None, :] * $(192)) + r12_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r12_group % $(8)) * $(24576)) + (r12_lane[None, :] * $(192)) + r12_row[:, None]) % $(192))), dtype=tl.bfloat16)
      r12_right = tl.load($(vmul_1_ptr) + (((((((r12_group % $(8)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r12_group % $(8)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r12_group % $(8)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r12_group % $(8)) * $(16384)) + (r12_lane[:, None] * $(128)) + r12_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r12_value = tl.dot(r12_left, r12_right)
      r12_value = r12_value.to(tl.bfloat16)
      tl.store($(vbmm_3_ptr) + ((r12_group * $(24576)) + (r12_row[:, None] * $(128)) + r12_col[None, :]), r12_value)
    }
  }

def oldMlaKeyReturnWidth (n : Nat) : ComputeKernel :=
  let vbmm_3_ptr : RegionName := "vbmm_3"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + ((z % $(192)) * $(128)) + ((z / $(192)) % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev oldMlaKeyReturn := oldMlaKeyReturnWidth 196608

def oldMlaKeyProgram : List ComputeStmt :=
  oldMlaForwardMask.surfaceBody ++
  oldMlaForwardMaskValue.surfaceBody ++
  oldMlaForwardScoreDot.surfaceBody ++
  oldMlaForwardScale.surfaceBody ++
  oldMlaForwardAdd.surfaceBody ++
  oldMlaForwardWiden.surfaceBody ++
  oldMlaForwardSoftmax.surfaceBody ++
  oldMlaKeyScoreGradDot.surfaceBody ++
  oldMlaKeyScoreGradWiden.surfaceBody ++
  oldMlaKeySoftmaxGradient.surfaceBody ++
  oldMlaKeyScoreGradRound.surfaceBody ++
  oldMlaKeyScoreGradScale.surfaceBody ++
  oldMlaKeyKeyGradDot.surfaceBody ++
  oldMlaKeyReturn.surfaceBody

theorem originalMlaKey_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dk.Kernels.original.surfaceBody=oldMlaKeyProgram := rfl

#axiomsClean originalMlaKey_source

def newMlaKeyScoreGradDot : ComputeKernel :=
  let input3_ptr : RegionName := "input3"
  let input2_ptr : RegionName := "input2"
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  triton {
    r5_row = tl.arange($(128))
    r5_col = tl.arange($(128))
    r5_lane = tl.arange($(128))
    for r5_group in range($(8)) {
      r5_left = tl.load($(input3_ptr) + (((((((r5_group % $(8)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r5_group % $(8)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(128)) % $(128)) * $(512)) + ((((((r5_group % $(8)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) / $(16384)) % $(4)) * $(128)) + ((((r5_group % $(8)) * $(16384)) + (r5_row[:, None] * $(128)) + r5_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r5_right = tl.load($(input2_ptr) + (((((((r5_group % $(8)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(65536)) % $(2)) * $(65536)) + ((((((r5_group % $(8)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(16384)) % $(4)) * $(16384)) + ((((((r5_group % $(8)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) / $(128)) % $(128)) * $(128)) + ((((r5_group % $(8)) * $(16384)) + (r5_col[None, :] * $(128)) + r5_lane[:, None]) % $(128))), dtype=tl.bfloat16)
      r5_value = tl.dot(r5_left, r5_right)
      r5_value = r5_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_1_ptr) + ((r5_group * $(16384)) + (r5_row[:, None] * $(128)) + r5_col[None, :]), r5_value)
    }
  }

def newMlaKeyScoreGradWidenWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_1_ptr : RegionName := "candidate_vbmm_1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.load($(candidate_vbmm_1_ptr) + ((((r6_z / $(65536)) % $(2)) * $(65536)) + (((r6_z / $(16384)) % $(4)) * $(16384)) + (((r6_z / $(128)) % $(128)) * $(128)) + (r6_z % $(128))), dtype=tl.bfloat16)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vto_copy_2_ptr) + r6_z, r6_value)
  }

abbrev newMlaKeyScoreGradWiden := newMlaKeyScoreGradWidenWidth 131072

def newMlaKeySoftmaxGradientWidth (n : Nat) : ComputeKernel :=
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  triton {
    r7_z = tl.arange($(n))
    r7_lane = tl.arange($(128))
    r7_row_values = tl.load($(candidate_vsoftmax_ptr) + ((((r7_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r7_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r7_z[:, None] / $(128)) % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_row_grad = tl.load($(candidate_vto_copy_2_ptr) + ((((r7_z[:, None] / $(65536)) % $(2)) * $(65536)) + (((r7_z[:, None] / $(16384)) % $(4)) * $(16384)) + (((r7_z[:, None] / $(128)) % $(128)) * $(128)) + (r7_lane[None, :] % $(128))), dtype=tl.float32)
    r7_weighted = r7_row_grad * r7_row_values
    r7_dot_grad = tl.sum(r7_weighted, axis=1)
    r7_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r7_z / $(65536)) % $(2)) * $(65536)) + (((r7_z / $(16384)) % $(4)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32) - r7_dot_grad) * tl.load($(candidate_vsoftmax_ptr) + ((((r7_z / $(65536)) % $(2)) * $(65536)) + (((r7_z / $(16384)) % $(4)) * $(16384)) + (((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(candidate_vsoftmax_backward_data_ptr) + r7_z, r7_value)
  }

abbrev newMlaKeySoftmaxGradient := newMlaKeySoftmaxGradientWidth 131072

def newMlaKeyMaskGradientWidth (n : Nat) : ComputeKernel :=
  let candidate_vtriu_ptr : RegionName := "candidate_vtriu"
  let candidate_vsoftmax_backward_data_ptr : RegionName := "candidate_vsoftmax_backward_data"
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.where(tl.load($(candidate_vtriu_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.int1), 0.0, tl.load($(candidate_vsoftmax_backward_data_ptr) + ((((r8_z / $(65536)) % $(2)) * $(65536)) + (((r8_z / $(16384)) % $(4)) * $(16384)) + (((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(candidate_vmasked_fill_1_ptr) + r8_z, r8_value)
  }

abbrev newMlaKeyMaskGradient := newMlaKeyMaskGradientWidth 131072

def newMlaKeyScoreGradRoundWidth (n : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_1_ptr : RegionName := "candidate_vmasked_fill_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r9_z = tl.arange($(n))
    r9_value = tl.load($(candidate_vmasked_fill_1_ptr) + ((((r9_z / $(65536)) % $(2)) * $(65536)) + (((r9_z / $(16384)) % $(4)) * $(16384)) + (((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32)
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r9_z, r9_value)
  }

abbrev newMlaKeyScoreGradRound := newMlaKeyScoreGradRoundWidth 131072

def newMlaKeyKeyGradDot : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r10_row = tl.arange($(192))
    r10_col = tl.arange($(128))
    r10_lane = tl.arange($(128))
    for r10_group in range($(8)) {
      r10_left = tl.load($(input0_ptr) + (((((((r10_group % $(8)) * $(24576)) + (r10_lane[None, :] * $(192)) + r10_row[:, None]) / $(98304)) % $(2)) * $(98304)) + ((((((r10_group % $(8)) * $(24576)) + (r10_lane[None, :] * $(192)) + r10_row[:, None]) / $(24576)) % $(4)) * $(24576)) + ((((((r10_group % $(8)) * $(24576)) + (r10_lane[None, :] * $(192)) + r10_row[:, None]) / $(192)) % $(128)) * $(192)) + ((((r10_group % $(8)) * $(24576)) + (r10_lane[None, :] * $(192)) + r10_row[:, None]) % $(192))), dtype=tl.bfloat16)
      r10_right = tl.load($(candidate_vto_copy_3_ptr) + (((((((r10_group % $(8)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r10_group % $(8)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r10_group % $(8)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(8)) * $(16384)) + (r10_lane[:, None] * $(128)) + r10_col[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_value = tl.dot(r10_left, r10_right)
      r10_value = r10_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r10_group * $(24576)) + (r10_row[:, None] * $(128)) + r10_col[None, :]), r10_value)
    }
  }

def newMlaKeyKeyGradScaleWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(candidate_vbmm_2_ptr) + ((((r11_z / $(24576)) % $(8)) * $(24576)) + (((r11_z / $(128)) % $(192)) * $(128)) + (r11_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.07216878364870322, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r11_z, r11_value)
  }

abbrev newMlaKeyKeyGradScale := newMlaKeyKeyGradScaleWidth 196608

def newMlaKeyReturnWidth (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vmul_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + ((z % $(192)) * $(128)) + ((z / $(192)) % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev newMlaKeyReturn := newMlaKeyReturnWidth 196608

def newMlaKeyProgram : List ComputeStmt :=
  newMlaForwardScoreDot.surfaceBody ++
  newMlaForwardWiden.surfaceBody ++
  newMlaForwardMask.surfaceBody ++
  newMlaForwardFill.surfaceBody ++
  newMlaForwardSoftmax.surfaceBody ++
  newMlaKeyScoreGradDot.surfaceBody ++
  newMlaKeyScoreGradWiden.surfaceBody ++
  newMlaKeySoftmaxGradient.surfaceBody ++
  newMlaKeyMaskGradient.surfaceBody ++
  newMlaKeyScoreGradRound.surfaceBody ++
  newMlaKeyKeyGradDot.surfaceBody ++
  newMlaKeyKeyGradScale.surfaceBody ++
  newMlaKeyReturn.surfaceBody

theorem candidateMlaKey_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dk.Kernels.candidate.surfaceBody=newMlaKeyProgram := rfl

#axiomsClean candidateMlaKey_source

end
end VeriTile.Triton.FP.BaddbmmMask
