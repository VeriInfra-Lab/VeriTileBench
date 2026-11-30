import bench.pretrain_kernels.tasks.local_fused_permute_padded.Kernels
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.DenseTile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Source

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def stageOriginal0 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vtopk_value_ptr : RegionName := "vtopk_value"
  triton {
    r0_z = tl.arange($(256))
    r0_lane = tl.arange($(128))
    r0_row_values = tl.load($(parameter0_ptr) + ((r0_z[:, None] * $(128)) + (r0_lane[None, :] % $(128))), dtype=tl.float32)
    r0_rank = tl.full([$(256), $(128)], $(0), dtype=tl.int64)
    for r0_other in range($(128)) {
      r0_other_value = tl.load($(parameter0_ptr) + ((r0_z[:, None] * $(128)) + (r0_other % $(128))), dtype=tl.float32)
      r0_other_nan = r0_other_value != r0_other_value
      r0_row_nan = r0_row_values != r0_row_values
      r0_strict = (r0_other_nan & (~ r0_row_nan)) | (((~ r0_other_nan) & (~ r0_row_nan)) & (r0_other_value > r0_row_values))
      r0_equal = (r0_other_nan & r0_row_nan) | (r0_other_value == r0_row_values)
      r0_rank = r0_rank + tl.where(r0_strict | (r0_equal & (r0_other < r0_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r0_selected = r0_rank == tl.cast($(0)[:, None], tl.int64)
    r0_value = tl.full([$(256)], $(0), dtype=tl.int64)
    for r0_cutoff in range($(128)) {
      r0_value = r0_value + tl.cast(tl.sum(r0_selected & (r0_lane[None, :] > r0_cutoff), axis=1), tl.int64)
    }
    r0_value = tl.load($(parameter0_ptr) + ((r0_z * $(128)) + (tl.cast(r0_value, tl.uint32) % $(128))), dtype=tl.float32)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(256)])
    tl.store($(vtopk_value_ptr) + r0_z, r0_value)
  }

def blockOriginal00 := (stageOriginal0.surfaceBody.drop 0).take 4
def loopOriginal00 : List ComputeStmt :=
  match stageOriginal0.surfaceBody[4]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal01 := (stageOriginal0.surfaceBody.drop 5).take 2
def loopOriginal01 : List ComputeStmt :=
  match stageOriginal0.surfaceBody[7]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal02 := (stageOriginal0.surfaceBody.drop 8).take 4
theorem piecesOriginal0 : stageOriginal0.surfaceBody = blockOriginal00 ++ [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal00] ++ blockOriginal01 ++ [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal01] ++ blockOriginal02 := rfl

def stageOriginal1 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vtopk_index_ptr : RegionName := "vtopk_index"
  triton {
    r1_z = tl.arange($(256))
    r1_lane = tl.arange($(128))
    r1_row_values = tl.load($(parameter0_ptr) + ((r1_z[:, None] * $(128)) + (r1_lane[None, :] % $(128))), dtype=tl.float32)
    r1_rank = tl.full([$(256), $(128)], $(0), dtype=tl.int64)
    for r1_other in range($(128)) {
      r1_other_value = tl.load($(parameter0_ptr) + ((r1_z[:, None] * $(128)) + (r1_other % $(128))), dtype=tl.float32)
      r1_other_nan = r1_other_value != r1_other_value
      r1_row_nan = r1_row_values != r1_row_values
      r1_strict = (r1_other_nan & (~ r1_row_nan)) | (((~ r1_other_nan) & (~ r1_row_nan)) & (r1_other_value > r1_row_values))
      r1_equal = (r1_other_nan & r1_row_nan) | (r1_other_value == r1_row_values)
      r1_rank = r1_rank + tl.where(r1_strict | (r1_equal & (r1_other < r1_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r1_selected = r1_rank == tl.cast($(0)[:, None], tl.int64)
    r1_value = tl.full([$(256)], $(0), dtype=tl.int64)
    for r1_cutoff in range($(128)) {
      r1_value = r1_value + tl.cast(tl.sum(r1_selected & (r1_lane[None, :] > r1_cutoff), axis=1), tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(256)])
    tl.store($(vtopk_index_ptr) + r1_z, r1_value)
  }

def blockOriginal10 := (stageOriginal1.surfaceBody.drop 0).take 4
def loopOriginal10 : List ComputeStmt :=
  match stageOriginal1.surfaceBody[4]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal11 := (stageOriginal1.surfaceBody.drop 5).take 2
def loopOriginal11 : List ComputeStmt :=
  match stageOriginal1.surfaceBody[7]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal12 := (stageOriginal1.surfaceBody.drop 8).take 2
theorem piecesOriginal1 : stageOriginal1.surfaceBody = blockOriginal10 ++ [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal10] ++ blockOriginal11 ++ [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal11] ++ blockOriginal12 := rfl

def stageOriginal2 : ComputeKernel :=
  let vtopk_index_ptr : RegionName := "vtopk_index"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    r2_z = tl.arange($(32768))
    r2_value = tl.broadcast_to(false, [$(32768)])
    for r2_lane in range($(1)) {
      r2_value = tl.where(tl.load($(vtopk_index_ptr) + ((r2_z / $(128)) % $(256)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), true, r2_value)
    }
    r2_value = tl.broadcast_to(r2_value, [$(32768)])
    tl.store($(vscatter_ptr) + r2_z, r2_value)
  }

def blockOriginal20 := (stageOriginal2.surfaceBody.drop 0).take 2
def loopOriginal20 : List ComputeStmt :=
  match stageOriginal2.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal21 := (stageOriginal2.surfaceBody.drop 3).take 2
theorem piecesOriginal2 : stageOriginal2.surfaceBody = blockOriginal20 ++ [.forRangeDyn "r2_lane" (.constNat 0) (.constNat 1) (.constNat 1) loopOriginal20] ++ blockOriginal21 := rfl

def stageOriginal3 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  triton {
    r3_z = tl.arange($(524288))
    r3_value = tl.load($(input0_ptr) + ((((r3_z / $(2048)) % $(256)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float64)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(524288)])
    tl.store($(vto_copy_5_ptr) + r3_z, r3_value)
  }

def stageOriginal4 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r4_z = tl.arange($(32768))
    r4_value = tl.where(tl.load($(vscatter_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(32768)])
    tl.store($(vto_copy_6_ptr) + r4_z, r4_value)
  }

def stageOriginal5 : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vsum_3_ptr : RegionName := "vsum_3"
  triton {
    r5_z = tl.arange($(128))
    r5_value = tl.full([$(128)], $(0), dtype=tl.int64)
    for r5_lane in range($(256)) {
      r5_value = r5_value + tl.load($(vto_copy_6_ptr) + ((r5_lane * $(128)) + r5_z), dtype=tl.int64)
    }
    r5_value = tl.broadcast_to(r5_value, [$(128)])
    tl.store($(vsum_3_ptr) + r5_z, r5_value)
  }

def blockOriginal50 := (stageOriginal5.surfaceBody.drop 0).take 2
def loopOriginal50 : List ComputeStmt :=
  match stageOriginal5.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal51 := (stageOriginal5.surfaceBody.drop 3).take 2
theorem piecesOriginal5 : stageOriginal5.surfaceBody = blockOriginal50 ++ [.forRangeDyn "r5_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopOriginal50] ++ blockOriginal51 := rfl

def stageOriginal6 : ComputeKernel :=
  let vsum_3_ptr : RegionName := "vsum_3"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r6_z = tl.arange($(128))
    r6_value = (tl.load($(vsum_3_ptr) + r6_z, dtype=tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(128)])
    tl.store($(vadd_2_ptr) + r6_z, r6_value)
  }

def stageOriginal7 : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vsub_3_ptr : RegionName := "vsub_3"
  triton {
    r7_z = tl.arange($(128))
    r7_value = (tl.load($(vadd_2_ptr) + r7_z, dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(128)])
    tl.store($(vsub_3_ptr) + r7_z, r7_value)
  }

def stageOriginal8 : ComputeKernel :=
  let vsub_3_ptr : RegionName := "vsub_3"
  let vfloor_divide_1_ptr : RegionName := "vfloor_divide_1"
  triton {
    r8_z = tl.arange($(128))
    r8_value = (tl.load($(vsub_3_ptr) + r8_z, dtype=tl.int64) / tl.full([], $(16), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(128)])
    tl.store($(vfloor_divide_1_ptr) + r8_z, r8_value)
  }

def stageOriginal9 : ComputeKernel :=
  let vfloor_divide_1_ptr : RegionName := "vfloor_divide_1"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r9_z = tl.arange($(128))
    r9_value = (tl.load($(vfloor_divide_1_ptr) + r9_z, dtype=tl.int64) * tl.full([], $(16), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(128)])
    tl.store($(vmul_1_ptr) + r9_z, r9_value)
  }

def stageOriginal10 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vcumsum_2_ptr : RegionName := "vcumsum_2"
  triton {
    r10_z = tl.arange($(128))
    r10_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(128)])
    for r10_lane in range($(128)) {
      r10_value = tl.where(r10_lane <= r10_z, (r10_value + tl.load($(vmul_1_ptr) + (r10_lane % $(128)), dtype=tl.int64)), r10_value)
    }
    r10_value = tl.broadcast_to(r10_value, [$(128)])
    tl.store($(vcumsum_2_ptr) + r10_z, r10_value)
  }

def blockOriginal100 := (stageOriginal10.surfaceBody.drop 0).take 2
def loopOriginal100 : List ComputeStmt :=
  match stageOriginal10.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal101 := (stageOriginal10.surfaceBody.drop 3).take 2
theorem piecesOriginal10 : stageOriginal10.surfaceBody = blockOriginal100 ++ [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal100] ++ blockOriginal101 := rfl

def stageOriginal11 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vcumsum_2_ptr : RegionName := "vcumsum_2"
  let vsub_4_ptr : RegionName := "vsub_4"
  triton {
    r11_z = tl.arange($(128))
    r11_value = (tl.load($(vcumsum_2_ptr) + r11_z, dtype=tl.int64) - tl.load($(vmul_1_ptr) + r11_z, dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(128)])
    tl.store($(vsub_4_ptr) + r11_z, r11_value)
  }

def stageOriginal12 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  triton {
    r12_z = tl.arange($(32768))
    r12_value = tl.where(tl.load($(vscatter_ptr) + ((((r12_z / $(128)) % $(256)) * $(128)) + (r12_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r12_value = tl.broadcast_to(r12_value, [$(32768)])
    tl.store($(vto_copy_7_ptr) + r12_z, r12_value)
  }

def stageOriginal13 : ComputeKernel :=
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  let vcumsum_3_ptr : RegionName := "vcumsum_3"
  triton {
    r13_z = tl.arange($(32768))
    r13_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(32768)])
    for r13_lane in range($(256)) {
      r13_value = tl.where(r13_lane <= ((r13_z / $(128)) % $(256)), (r13_value + tl.load($(vto_copy_7_ptr) + (((r13_lane % $(256)) * $(128)) + (r13_z % $(128))), dtype=tl.int64)), r13_value)
    }
    r13_value = tl.broadcast_to(r13_value, [$(32768)])
    tl.store($(vcumsum_3_ptr) + r13_z, r13_value)
  }

def blockOriginal130 := (stageOriginal13.surfaceBody.drop 0).take 2
def loopOriginal130 : List ComputeStmt :=
  match stageOriginal13.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal131 := (stageOriginal13.surfaceBody.drop 3).take 2
theorem piecesOriginal13 : stageOriginal13.surfaceBody = blockOriginal130 ++ [.forRangeDyn "r13_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopOriginal130] ++ blockOriginal131 := rfl

def stageOriginal14 : ComputeKernel :=
  let vcumsum_3_ptr : RegionName := "vcumsum_3"
  let vsub_5_ptr : RegionName := "vsub_5"
  triton {
    r14_z = tl.arange($(32768))
    r14_value = (tl.load($(vcumsum_3_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r14_value = tl.broadcast_to(r14_value, [$(32768)])
    tl.store($(vsub_5_ptr) + r14_z, r14_value)
  }

def stageOriginal15 : ComputeKernel :=
  let vsub_4_ptr : RegionName := "vsub_4"
  let vsub_5_ptr : RegionName := "vsub_5"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r15_z = tl.arange($(32768))
    r15_value = (tl.load($(vsub_5_ptr) + ((((r15_z / $(128)) % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int64) + tl.load($(vsub_4_ptr) + (r15_z % $(128)), dtype=tl.int64))
    r15_value = tl.broadcast_to(r15_value, [$(32768)])
    tl.store($(vadd_3_ptr) + r15_z, r15_value)
  }

def stageOriginal16 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vadd_3_ptr : RegionName := "vadd_3"
  let vwhere_4_ptr : RegionName := "vwhere_4"
  triton {
    r16_z = tl.arange($(32768))
    r16_value = tl.where(tl.load($(vscatter_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int1), tl.load($(vadd_3_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r16_value = tl.broadcast_to(r16_value, [$(32768)])
    tl.store($(vwhere_4_ptr) + r16_z, r16_value)
  }

def stageOriginal17 : ComputeKernel :=
  let vwhere_4_ptr : RegionName := "vwhere_4"
  let veq_ptr : RegionName := "veq"
  triton {
    r17_z = tl.arange($(60817408))
    r17_value = (tl.cast(((r17_z / $(32768)) % $(1856)), tl.int64) == tl.load($(vwhere_4_ptr) + (((((r17_z % $(32768)) / $(128)) % $(256)) * $(128)) + ((r17_z % $(32768)) % $(128))), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(60817408)])
    tl.store($(veq_ptr) + r17_z, r17_value)
  }

def stageOriginal18 : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vwhere_5_ptr : RegionName := "vwhere_5"
  triton {
    r18_z = tl.arange($(60817408))
    r18_value = tl.where(tl.load($(veq_ptr) + ((((r18_z / $(32768)) % $(1856)) * $(32768)) + (r18_z % $(32768))), dtype=tl.int1), tl.cast((((r18_z % $(32768)) / $(128)) % $(256)), tl.int64), tl.full([], $(0), dtype=tl.int64))
    r18_value = tl.broadcast_to(r18_value, [$(60817408)])
    tl.store($(vwhere_5_ptr) + r18_z, r18_value)
  }

def stageOriginal19 : ComputeKernel :=
  let vwhere_5_ptr : RegionName := "vwhere_5"
  let vsum_4_ptr : RegionName := "vsum_4"
  triton {
    r19_z = tl.arange($(1856))
    r19_value = tl.full([$(1856)], $(0), dtype=tl.int64)
    for r19_lane in range($(32768)) {
      r19_value = r19_value + tl.load($(vwhere_5_ptr) + ((r19_z * $(32768)) + r19_lane), dtype=tl.int64)
    }
    r19_value = tl.broadcast_to(r19_value, [$(1856)])
    tl.store($(vsum_4_ptr) + r19_z, r19_value)
  }

def blockOriginal190 := (stageOriginal19.surfaceBody.drop 0).take 2
def loopOriginal190 : List ComputeStmt :=
  match stageOriginal19.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal191 := (stageOriginal19.surfaceBody.drop 3).take 2
theorem piecesOriginal19 : stageOriginal19.surfaceBody = blockOriginal190 ++ [.forRangeDyn "r19_lane" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal190] ++ blockOriginal191 := rfl

def stageOriginal20 : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vany_2_ptr : RegionName := "vany_2"
  triton {
    r20_z = tl.arange($(1856))
    r20_lane = tl.arange($(32768))
    r20_value = tl.sum(tl.load($(veq_ptr) + ((r20_z[:, None] * $(32768)) + (r20_lane[None, :] % $(32768))), dtype=tl.int1), axis=1) > $(0)
    r20_value = tl.broadcast_to(r20_value, [$(1856)])
    tl.store($(vany_2_ptr) + r20_z, r20_value)
  }

def stageOriginal21 : ComputeKernel :=
  let vto_copy_5_ptr : RegionName := "vto_copy_5"
  let vsum_4_ptr : RegionName := "vsum_4"
  let vindex_ptr : RegionName := "vindex"
  triton {
    r21_z = tl.arange($(3801088))
    r21_value = tl.load($(vto_copy_5_ptr) + (((tl.load($(vsum_4_ptr) + ((r21_z / $(2048)) % $(1856)), dtype=tl.int64) % $(256)) * $(2048)) + (r21_z % $(2048))), dtype=tl.bfloat16)
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(3801088)])
    tl.store($(vindex_ptr) + r21_z, r21_value)
  }

def stageOriginal22 : ComputeKernel :=
  let vany_2_ptr : RegionName := "vany_2"
  let vindex_ptr : RegionName := "vindex"
  let vwhere_6_ptr : RegionName := "vwhere_6"
  triton {
    r22_z = tl.arange($(3801088))
    r22_value = tl.where(tl.load($(vany_2_ptr) + ((r22_z / $(2048)) % $(1856)), dtype=tl.int1), tl.load($(vindex_ptr) + ((((r22_z / $(2048)) % $(1856)) * $(2048)) + (r22_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(3801088)])
    tl.store($(vwhere_6_ptr) + r22_z, r22_value)
  }

def stageOriginal23 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vwhere_6_ptr : RegionName := "vwhere_6"
  triton {
    z = tl.arange($(3801088))
    value = tl.load($(vwhere_6_ptr) + ((((z / $(2048)) % $(1856)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(3801088)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.original.surfaceBody =
  stageOriginal0.surfaceBody ++
  stageOriginal1.surfaceBody ++
  stageOriginal2.surfaceBody ++
  stageOriginal3.surfaceBody ++
  stageOriginal4.surfaceBody ++
  stageOriginal5.surfaceBody ++
  stageOriginal6.surfaceBody ++
  stageOriginal7.surfaceBody ++
  stageOriginal8.surfaceBody ++
  stageOriginal9.surfaceBody ++
  stageOriginal10.surfaceBody ++
  stageOriginal11.surfaceBody ++
  stageOriginal12.surfaceBody ++
  stageOriginal13.surfaceBody ++
  stageOriginal14.surfaceBody ++
  stageOriginal15.surfaceBody ++
  stageOriginal16.surfaceBody ++
  stageOriginal17.surfaceBody ++
  stageOriginal18.surfaceBody ++
  stageOriginal19.surfaceBody ++
  stageOriginal20.surfaceBody ++
  stageOriginal21.surfaceBody ++
  stageOriginal22.surfaceBody ++
  stageOriginal23.surfaceBody := rfl

#axiomsClean original_source

abbrev stageCandidate0 := VeriTile.Triton.FP.FusedPermutePair.stageCandidate0

def blockCandidate00 := (stageCandidate0.surfaceBody.drop 0).take 4
def loopCandidate00 : List ComputeStmt :=
  match stageCandidate0.surfaceBody[4]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate01 := (stageCandidate0.surfaceBody.drop 5).take 2
def loopCandidate01 : List ComputeStmt :=
  match stageCandidate0.surfaceBody[7]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate02 := (stageCandidate0.surfaceBody.drop 8).take 4
theorem piecesCandidate0 : stageCandidate0.surfaceBody = blockCandidate00 ++ [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate00] ++ blockCandidate01 ++ [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate01] ++ blockCandidate02 := rfl

abbrev stageCandidate1 := VeriTile.Triton.FP.FusedPermutePair.stageCandidate1

def blockCandidate10 := (stageCandidate1.surfaceBody.drop 0).take 4
def loopCandidate10 : List ComputeStmt :=
  match stageCandidate1.surfaceBody[4]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate11 := (stageCandidate1.surfaceBody.drop 5).take 2
def loopCandidate11 : List ComputeStmt :=
  match stageCandidate1.surfaceBody[7]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate12 := (stageCandidate1.surfaceBody.drop 8).take 2
theorem piecesCandidate1 : stageCandidate1.surfaceBody = blockCandidate10 ++ [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate10] ++ blockCandidate11 ++ [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate11] ++ blockCandidate12 := rfl

abbrev stageCandidate2 := VeriTile.Triton.FP.FusedPermutePair.stageCandidate2

def blockCandidate20 := (stageCandidate2.surfaceBody.drop 0).take 2
def loopCandidate20 : List ComputeStmt :=
  match stageCandidate2.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate21 := (stageCandidate2.surfaceBody.drop 3).take 2
theorem piecesCandidate2 : stageCandidate2.surfaceBody = blockCandidate20 ++ [.forRangeDyn "r2_lane" (.constNat 0) (.constNat 1) (.constNat 1) loopCandidate20] ++ blockCandidate21 := rfl

def stageCandidate3 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r3_z = tl.arange($(524288))
    r3_value = tl.load($(input0_ptr) + ((((r3_z / $(2048)) % $(256)) * $(2048)) + (r3_z % $(2048))), dtype=tl.float64)
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(524288)])
    tl.store($(candidate_vto_copy_5_ptr) + r3_z, r3_value)
  }

def stageCandidate4 : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r4_z = tl.arange($(32768))
    r4_value = tl.where(tl.load($(candidate_vscatter_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(32768)])
    tl.store($(candidate_vto_copy_6_ptr) + r4_z, r4_value)
  }

def stageCandidate5 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r5_z = tl.arange($(32768))
    r5_value = (tl.load($(candidate_vto_copy_6_ptr) + ((((r5_z / $(128)) % $(256)) * $(128)) + (r5_z % $(128))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(32768)])
    tl.store($(candidate_vto_copy_7_ptr) + r5_z, r5_value)
  }

def stageCandidate6 : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r6_z = tl.arange($(32768))
    r6_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r6_z / $(128)) % $(256)) * $(128)) + (r6_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(32768)])
    tl.store($(candidate_vto_copy_8_ptr) + r6_z, r6_value)
  }

def stageCandidate7 : ComputeKernel :=
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r7_z = tl.arange($(128))
    r7_value = tl.full([$(128)], $(0), dtype=tl.int64)
    for r7_lane in range($(256)) {
      r7_value = r7_value + tl.load($(candidate_vto_copy_8_ptr) + ((r7_lane * $(128)) + r7_z), dtype=tl.int64)
    }
    r7_value = tl.broadcast_to(r7_value, [$(128)])
    tl.store($(candidate_vsum_3_ptr) + r7_z, r7_value)
  }

def blockCandidate70 := (stageCandidate7.surfaceBody.drop 0).take 2
def loopCandidate70 : List ComputeStmt :=
  match stageCandidate7.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate71 := (stageCandidate7.surfaceBody.drop 3).take 2
theorem piecesCandidate7 : stageCandidate7.surfaceBody = blockCandidate70 ++ [.forRangeDyn "r7_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate70] ++ blockCandidate71 := rfl

def stageCandidate8 : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r8_z = tl.arange($(128))
    r8_value = (tl.load($(candidate_vsum_3_ptr) + r8_z, dtype=tl.int64) + tl.full([], $(16), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(128)])
    tl.store($(candidate_vadd_2_ptr) + r8_z, r8_value)
  }

def stageCandidate9 : ComputeKernel :=
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vsub_3_ptr : RegionName := "candidate_vsub_3"
  triton {
    r9_z = tl.arange($(128))
    r9_value = (tl.load($(candidate_vadd_2_ptr) + r9_z, dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(128)])
    tl.store($(candidate_vsub_3_ptr) + r9_z, r9_value)
  }

def stageCandidate10 : ComputeKernel :=
  let candidate_vsub_3_ptr : RegionName := "candidate_vsub_3"
  let candidate_vfloor_divide_1_ptr : RegionName := "candidate_vfloor_divide_1"
  triton {
    r10_z = tl.arange($(128))
    r10_value = (tl.load($(candidate_vsub_3_ptr) + r10_z, dtype=tl.int64) / tl.full([], $(16), dtype=tl.int64))
    r10_value = tl.broadcast_to(r10_value, [$(128)])
    tl.store($(candidate_vfloor_divide_1_ptr) + r10_z, r10_value)
  }

def stageCandidate11 : ComputeKernel :=
  let candidate_vfloor_divide_1_ptr : RegionName := "candidate_vfloor_divide_1"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r11_z = tl.arange($(128))
    r11_value = (tl.load($(candidate_vfloor_divide_1_ptr) + r11_z, dtype=tl.int64) * tl.full([], $(16), dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(128)])
    tl.store($(candidate_vmul_1_ptr) + r11_z, r11_value)
  }

def stageCandidate12 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcumsum_2_ptr : RegionName := "candidate_vcumsum_2"
  triton {
    r12_z = tl.arange($(128))
    r12_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(128)])
    for r12_lane in range($(128)) {
      r12_value = tl.where(r12_lane <= r12_z, (r12_value + tl.load($(candidate_vmul_1_ptr) + (r12_lane % $(128)), dtype=tl.int64)), r12_value)
    }
    r12_value = tl.broadcast_to(r12_value, [$(128)])
    tl.store($(candidate_vcumsum_2_ptr) + r12_z, r12_value)
  }

def blockCandidate120 := (stageCandidate12.surfaceBody.drop 0).take 2
def loopCandidate120 : List ComputeStmt :=
  match stageCandidate12.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate121 := (stageCandidate12.surfaceBody.drop 3).take 2
theorem piecesCandidate12 : stageCandidate12.surfaceBody = blockCandidate120 ++ [.forRangeDyn "r12_lane" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate120] ++ blockCandidate121 := rfl

def stageCandidate13 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcumsum_2_ptr : RegionName := "candidate_vcumsum_2"
  let candidate_vsub_4_ptr : RegionName := "candidate_vsub_4"
  triton {
    r13_z = tl.arange($(128))
    r13_value = (tl.load($(candidate_vcumsum_2_ptr) + r13_z, dtype=tl.int64) - tl.load($(candidate_vmul_1_ptr) + r13_z, dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(128)])
    tl.store($(candidate_vsub_4_ptr) + r13_z, r13_value)
  }

def stageCandidate14 : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  triton {
    r14_z = tl.arange($(32768))
    r14_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r14_value = tl.broadcast_to(r14_value, [$(32768)])
    tl.store($(candidate_vto_copy_9_ptr) + r14_z, r14_value)
  }

def stageCandidate15 : ComputeKernel :=
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vcumsum_3_ptr : RegionName := "candidate_vcumsum_3"
  triton {
    r15_z = tl.arange($(32768))
    r15_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(32768)])
    for r15_lane in range($(256)) {
      r15_value = tl.where(r15_lane <= ((r15_z / $(128)) % $(256)), (r15_value + tl.load($(candidate_vto_copy_9_ptr) + (((r15_lane % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int64)), r15_value)
    }
    r15_value = tl.broadcast_to(r15_value, [$(32768)])
    tl.store($(candidate_vcumsum_3_ptr) + r15_z, r15_value)
  }

def blockCandidate150 := (stageCandidate15.surfaceBody.drop 0).take 2
def loopCandidate150 : List ComputeStmt :=
  match stageCandidate15.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate151 := (stageCandidate15.surfaceBody.drop 3).take 2
theorem piecesCandidate15 : stageCandidate15.surfaceBody = blockCandidate150 ++ [.forRangeDyn "r15_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate150] ++ blockCandidate151 := rfl

def stageCandidate16 : ComputeKernel :=
  let candidate_vcumsum_3_ptr : RegionName := "candidate_vcumsum_3"
  let candidate_vsub_5_ptr : RegionName := "candidate_vsub_5"
  triton {
    r16_z = tl.arange($(32768))
    r16_value = (tl.load($(candidate_vcumsum_3_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r16_value = tl.broadcast_to(r16_value, [$(32768)])
    tl.store($(candidate_vsub_5_ptr) + r16_z, r16_value)
  }

def stageCandidate17 : ComputeKernel :=
  let candidate_vsub_4_ptr : RegionName := "candidate_vsub_4"
  let candidate_vsub_5_ptr : RegionName := "candidate_vsub_5"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r17_z = tl.arange($(32768))
    r17_value = (tl.load($(candidate_vsub_5_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int64) + tl.load($(candidate_vsub_4_ptr) + (r17_z % $(128)), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(32768)])
    tl.store($(candidate_vadd_3_ptr) + r17_z, r17_value)
  }

def stageCandidate18 : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    r18_z = tl.arange($(32768))
    r18_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int1), tl.load($(candidate_vadd_3_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r18_value = tl.broadcast_to(r18_value, [$(32768)])
    tl.store($(candidate_vwhere_4_ptr) + r18_z, r18_value)
  }

def stageCandidate19 : ComputeKernel :=
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  let candidate_vwhere_5_ptr : RegionName := "candidate_vwhere_5"
  triton {
    r19_z = tl.arange($(32768))
    r19_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r19_z / $(128)) % $(256)) * $(128)) + (r19_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_4_ptr) + ((((r19_z / $(128)) % $(256)) * $(128)) + (r19_z % $(128))), dtype=tl.int64), tl.full([], $(1856), dtype=tl.int64))
    r19_value = tl.broadcast_to(r19_value, [$(32768)])
    tl.store($(candidate_vwhere_5_ptr) + r19_z, r19_value)
  }

def stageCandidate20 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vwhere_6_ptr : RegionName := "candidate_vwhere_6"
  triton {
    r20_z = tl.arange($(67108864))
    r20_value = tl.where(tl.load($(candidate_vto_copy_7_ptr) + ((((r20_z / $(262144)) % $(256)) * $(128)) + ((r20_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_5_ptr) + ((((r20_z / $(262144)) % $(256)) * $(2048)) + (r20_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(67108864)])
    tl.store($(candidate_vwhere_6_ptr) + r20_z, r20_value)
  }

def stageCandidate21 : ComputeKernel :=
  let candidate_vwhere_5_ptr : RegionName := "candidate_vwhere_5"
  let candidate_vwhere_6_ptr : RegionName := "candidate_vwhere_6"
  let candidate_vscatter_add_2_ptr : RegionName := "candidate_vscatter_add_2"
  triton {
    r21_z = tl.arange($(3803136))
    r21_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(3803136)])
    for r21_lane in range($(32768)) {
      r21_value = tl.where(tl.load($(candidate_vwhere_5_ptr) + ((((r21_lane / $(128)) % $(256)) * $(128)) + (r21_lane % $(128))), dtype=tl.int64) == tl.cast(((r21_z / $(2048)) % $(1857)), tl.int64), (r21_value + tl.load($(candidate_vwhere_6_ptr) + ((((((r21_lane * $(2048)) + (r21_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r21_lane % $(128)) * $(2048)) + (r21_z % $(2048))), dtype=tl.bfloat16)), r21_value)
    }
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(3803136)])
    tl.store($(candidate_vscatter_add_2_ptr) + r21_z, r21_value)
  }

def blockCandidate210 := (stageCandidate21.surfaceBody.drop 0).take 2
def loopCandidate210 : List ComputeStmt :=
  match stageCandidate21.surfaceBody[2]? with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate211 := (stageCandidate21.surfaceBody.drop 3).take 3
theorem piecesCandidate21 : stageCandidate21.surfaceBody = blockCandidate210 ++ [.forRangeDyn "r21_lane" (.constNat 0) (.constNat 32768) (.constNat 1) loopCandidate210] ++ blockCandidate211 := rfl

def stageCandidate22 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vscatter_add_2_ptr : RegionName := "candidate_vscatter_add_2"
  triton {
    z = tl.arange($(3801088))
    value = tl.load($(candidate_vscatter_add_2_ptr) + ((((z / $(2048)) % $(1856)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(3801088)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_fused_permute_padded.Kernels.candidate.surfaceBody =
  stageCandidate0.surfaceBody ++
  stageCandidate1.surfaceBody ++
  stageCandidate2.surfaceBody ++
  stageCandidate3.surfaceBody ++
  stageCandidate4.surfaceBody ++
  stageCandidate5.surfaceBody ++
  stageCandidate6.surfaceBody ++
  stageCandidate7.surfaceBody ++
  stageCandidate8.surfaceBody ++
  stageCandidate9.surfaceBody ++
  stageCandidate10.surfaceBody ++
  stageCandidate11.surfaceBody ++
  stageCandidate12.surfaceBody ++
  stageCandidate13.surfaceBody ++
  stageCandidate14.surfaceBody ++
  stageCandidate15.surfaceBody ++
  stageCandidate16.surfaceBody ++
  stageCandidate17.surfaceBody ++
  stageCandidate18.surfaceBody ++
  stageCandidate19.surfaceBody ++
  stageCandidate20.surfaceBody ++
  stageCandidate21.surfaceBody ++
  stageCandidate22.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.FusedPermutePaddedPair
