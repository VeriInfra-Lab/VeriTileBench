import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.TiledDot
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.MlaKeySource
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Kernels

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

def oldMlaQueryQueryGradDot : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let input1_ptr : RegionName := "input1"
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

def oldMlaQueryReturnWidth (n : Nat) : ComputeKernel :=
  let vbmm_3_ptr : RegionName := "vbmm_3"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vbmm_3_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev oldMlaQueryReturn := oldMlaQueryReturnWidth 196608

def oldMlaQueryProgram : List ComputeStmt :=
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
  oldMlaQueryQueryGradDot.surfaceBody ++
  oldMlaQueryReturn.surfaceBody

theorem originalMlaQuery_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq.Kernels.original.surfaceBody = oldMlaQueryProgram := rfl

theorem mlaQueryDot_offset (group : Nat) (i : TileIndex [128,192]) :
    TiledDot.offset [128,192] group i = group * 24576 + i.1.val * 192 + i.2.1.val := by
  simp [TiledDot.offset,TileShape.product,TileShape.linearIndex,Nat.add_assoc]

theorem mlaQueryDot_offset_injective (group : Nat) :
    Function.Injective (fun i : TileIndex [128,192] => group * 24576 + i.1.val * 192 + i.2.1.val) := by
  intro i j same
  apply TiledDot.offset_injective [128,192] group
  rw [mlaQueryDot_offset,mlaQueryDot_offset]
  exact same

#axiomsClean mlaQueryDot_offset
#axiomsClean mlaQueryDot_offset_injective
#axiomsClean originalMlaQuery_source

def newMlaQueryQueryGradDot : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let input1_ptr : RegionName := "input1"
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  triton {
    r10_row = tl.arange($(128))
    r10_col = tl.arange($(192))
    r10_lane = tl.arange($(128))
    for r10_group in range($(8)) {
      r10_left = tl.load($(candidate_vto_copy_3_ptr) + (((((((r10_group % $(8)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(65536)) % $(2)) * $(65536)) + ((((((r10_group % $(8)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(16384)) % $(4)) * $(16384)) + ((((((r10_group % $(8)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) / $(128)) % $(128)) * $(128)) + ((((r10_group % $(8)) * $(16384)) + (r10_row[:, None] * $(128)) + r10_lane[None, :]) % $(128))), dtype=tl.bfloat16)
      r10_right = tl.load($(input1_ptr) + (((((((r10_group % $(8)) * $(24576)) + (r10_lane[:, None] * $(192)) + r10_col[None, :]) / $(98304)) % $(2)) * $(98304)) + ((((((r10_group % $(8)) * $(24576)) + (r10_lane[:, None] * $(192)) + r10_col[None, :]) / $(24576)) % $(4)) * $(24576)) + ((((((r10_group % $(8)) * $(24576)) + (r10_lane[:, None] * $(192)) + r10_col[None, :]) / $(192)) % $(128)) * $(192)) + ((((r10_group % $(8)) * $(24576)) + (r10_lane[:, None] * $(192)) + r10_col[None, :]) % $(192))), dtype=tl.bfloat16)
      r10_value = tl.dot(r10_left, r10_right)
      r10_value = r10_value.to(tl.bfloat16)
      tl.store($(candidate_vbmm_2_ptr) + ((r10_group * $(24576)) + (r10_row[:, None] * $(192)) + r10_col[None, :]), r10_value)
    }
  }

def newMlaQueryQueryGradScaleWidth (n : Nat) : ComputeKernel :=
  let candidate_vbmm_2_ptr : RegionName := "candidate_vbmm_2"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(candidate_vbmm_2_ptr) + ((((r11_z / $(24576)) % $(8)) * $(24576)) + (((r11_z / $(192)) % $(128)) * $(192)) + (r11_z % $(192))), dtype=tl.bfloat16) * tl.cast(0.07216878364870322, tl.bfloat16))
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r11_z, r11_value)
  }

abbrev newMlaQueryQueryGradScale := newMlaQueryQueryGradScaleWidth 196608

def newMlaQueryReturnWidth (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vmul_ptr) + ((((z / $(98304)) % $(2)) * $(98304)) + (((z / $(24576)) % $(4)) * $(24576)) + (((z / $(192)) % $(128)) * $(192)) + (z % $(192))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

abbrev newMlaQueryReturn := newMlaQueryReturnWidth 196608

def newMlaQueryProgram : List ComputeStmt :=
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
  newMlaQueryQueryGradDot.surfaceBody ++
  newMlaQueryQueryGradScale.surfaceBody ++
  newMlaQueryReturn.surfaceBody

theorem candidateMlaQuery_source :
    VeriTile.Bench.PretrainKernels.local_attention_baddbmm_mla_dq.Kernels.candidate.surfaceBody = newMlaQueryProgram := rfl

#axiomsClean candidateMlaQuery_source

end
end VeriTile.Triton.FP.BaddbmmMask
