import bench.pretrain_kernels.tasks.local_fused_unpermute_dmerging_probs.Kernels
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.DenseTile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Source

namespace VeriTile.Triton.FP.FusedDMergingPair
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def stageOriginal0 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vtopk_value_ptr : RegionName := "vtopk_value"
  triton {
    r0_z = tl.arange($(1536))
    r0_lane = tl.arange($(128))
    r0_row_values = tl.load($(parameter0_ptr) + ((((r0_z[:, None] / $(6)) % $(256)) * $(128)) + (r0_lane[None, :] % $(128))), dtype=tl.float32)
    r0_rank = tl.full([$(1536), $(128)], $(0), dtype=tl.int64)
    for r0_other in range($(128)) {
      r0_other_value = tl.load($(parameter0_ptr) + ((((r0_z[:, None] / $(6)) % $(256)) * $(128)) + (r0_other % $(128))), dtype=tl.float32)
      r0_other_nan = r0_other_value != r0_other_value
      r0_row_nan = r0_row_values != r0_row_values
      r0_strict = (r0_other_nan & (~ r0_row_nan)) | (((~ r0_other_nan) & (~ r0_row_nan)) & (r0_other_value > r0_row_values))
      r0_equal = (r0_other_nan & r0_row_nan) | (r0_other_value == r0_row_values)
      r0_rank = r0_rank + tl.where(r0_strict | (r0_equal & (r0_other < r0_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r0_selected = r0_rank == tl.cast((r0_z % $(6))[:, None], tl.int64)
    r0_value = tl.full([$(1536)], $(0), dtype=tl.int64)
    for r0_cutoff in range($(128)) {
      r0_value = r0_value + tl.cast(tl.sum(r0_selected & (r0_lane[None, :] > r0_cutoff), axis=1), tl.int64)
    }
    r0_value = tl.load($(parameter0_ptr) + ((((r0_z / $(6)) % $(256)) * $(128)) + (tl.cast(r0_value, tl.uint32) % $(128))), dtype=tl.float32)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(1536)])
    tl.store($(vtopk_value_ptr) + r0_z, r0_value)
  }

def blockOriginal00 := (stageOriginal0.surfaceBody.drop 0).take 4
def loopOriginal00 : List ComputeStmt :=
  match (stageOriginal0.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal01 := (stageOriginal0.surfaceBody.drop 5).take 2
def loopOriginal01 : List ComputeStmt :=
  match (stageOriginal0.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal02 := (stageOriginal0.surfaceBody.drop 8).take 4
theorem piecesOriginal0 : stageOriginal0.surfaceBody = blockOriginal00 ++ [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal00] ++ blockOriginal01 ++ [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal01] ++ blockOriginal02 := rfl

def stageOriginal1 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vtopk_index_ptr : RegionName := "vtopk_index"
  triton {
    r1_z = tl.arange($(1536))
    r1_lane = tl.arange($(128))
    r1_row_values = tl.load($(parameter0_ptr) + ((((r1_z[:, None] / $(6)) % $(256)) * $(128)) + (r1_lane[None, :] % $(128))), dtype=tl.float32)
    r1_rank = tl.full([$(1536), $(128)], $(0), dtype=tl.int64)
    for r1_other in range($(128)) {
      r1_other_value = tl.load($(parameter0_ptr) + ((((r1_z[:, None] / $(6)) % $(256)) * $(128)) + (r1_other % $(128))), dtype=tl.float32)
      r1_other_nan = r1_other_value != r1_other_value
      r1_row_nan = r1_row_values != r1_row_values
      r1_strict = (r1_other_nan & (~ r1_row_nan)) | (((~ r1_other_nan) & (~ r1_row_nan)) & (r1_other_value > r1_row_values))
      r1_equal = (r1_other_nan & r1_row_nan) | (r1_other_value == r1_row_values)
      r1_rank = r1_rank + tl.where(r1_strict | (r1_equal & (r1_other < r1_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r1_selected = r1_rank == tl.cast((r1_z % $(6))[:, None], tl.int64)
    r1_value = tl.full([$(1536)], $(0), dtype=tl.int64)
    for r1_cutoff in range($(128)) {
      r1_value = r1_value + tl.cast(tl.sum(r1_selected & (r1_lane[None, :] > r1_cutoff), axis=1), tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(1536)])
    tl.store($(vtopk_index_ptr) + r1_z, r1_value)
  }

def blockOriginal10 := (stageOriginal1.surfaceBody.drop 0).take 4
def loopOriginal10 : List ComputeStmt :=
  match (stageOriginal1.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal11 := (stageOriginal1.surfaceBody.drop 5).take 2
def loopOriginal11 : List ComputeStmt :=
  match (stageOriginal1.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal12 := (stageOriginal1.surfaceBody.drop 8).take 2
theorem piecesOriginal1 : stageOriginal1.surfaceBody = blockOriginal10 ++ [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal10] ++ blockOriginal11 ++ [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopOriginal11] ++ blockOriginal12 := rfl

def stageOriginal2 : ComputeKernel :=
  let vtopk_index_ptr : RegionName := "vtopk_index"
  let vscatter_ptr : RegionName := "vscatter"
  triton {
    r2_z = tl.arange($(32768))
    r2_value = tl.broadcast_to(false, [$(32768)])
    for r2_lane in range($(6)) {
      r2_value = tl.where(tl.load($(vtopk_index_ptr) + ((((r2_z / $(128)) % $(256)) * $(6)) + (r2_lane % $(6))), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), true, r2_value)
    }
    r2_value = tl.broadcast_to(r2_value, [$(32768)])
    tl.store($(vscatter_ptr) + r2_z, r2_value)
  }

def blockOriginal20 := (stageOriginal2.surfaceBody.drop 0).take 2
def loopOriginal20 : List ComputeStmt :=
  match (stageOriginal2.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal21 := (stageOriginal2.surfaceBody.drop 3).take 2
theorem piecesOriginal2 : stageOriginal2.surfaceBody = blockOriginal20 ++ [.forRangeDyn "r2_lane" (.constNat 0) (.constNat 6) (.constNat 1) loopOriginal20] ++ blockOriginal21 := rfl

def stageOriginal3 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vsort_value_ptr : RegionName := "vsort_value"
  triton {
    r3_z = tl.arange($(32768))
    r3_lane = tl.arange($(32768))
    r3_row_values = tl.load($(vscatter_ptr) + (((r3_lane[None, :] % $(256)) * $(128)) + ((r3_lane[None, :] / $(256)) % $(128))), dtype=tl.int1)
    r3_rank = tl.full([$(32768), $(32768)], $(0), dtype=tl.int64)
    for r3_other in range($(32768)) {
      r3_rank = r3_rank + tl.where(((tl.load($(vscatter_ptr) + (((r3_other % $(256)) * $(128)) + ((r3_other / $(256)) % $(128))), dtype=tl.int1) & (~ r3_row_values)) | (((tl.load($(vscatter_ptr) + (((r3_other % $(256)) * $(128)) + ((r3_other / $(256)) % $(128))), dtype=tl.int1) & r3_row_values) | ((~ tl.load($(vscatter_ptr) + (((r3_other % $(256)) * $(128)) + ((r3_other / $(256)) % $(128))), dtype=tl.int1)) & (~ r3_row_values))) & (r3_other < r3_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r3_selected = r3_rank == tl.cast(r3_z[:, None], tl.int64)
    r3_value = tl.sum(r3_selected & r3_row_values, axis=1) > $(0)
    r3_value = tl.broadcast_to(r3_value, [$(32768)])
    tl.store($(vsort_value_ptr) + r3_z, r3_value)
  }

def blockOriginal30 := (stageOriginal3.surfaceBody.drop 0).take 4
def loopOriginal30 : List ComputeStmt :=
  match (stageOriginal3.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal31 := (stageOriginal3.surfaceBody.drop 5).take 4
theorem piecesOriginal3 : stageOriginal3.surfaceBody = blockOriginal30 ++ [.forRangeDyn "r3_other" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal30] ++ blockOriginal31 := rfl

def stageOriginal4 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vsort_index_ptr : RegionName := "vsort_index"
  triton {
    r4_z = tl.arange($(32768))
    r4_lane = tl.arange($(32768))
    r4_row_values = tl.load($(vscatter_ptr) + (((r4_lane[None, :] % $(256)) * $(128)) + ((r4_lane[None, :] / $(256)) % $(128))), dtype=tl.int1)
    r4_rank = tl.full([$(32768), $(32768)], $(0), dtype=tl.int64)
    for r4_other in range($(32768)) {
      r4_rank = r4_rank + tl.where(((tl.load($(vscatter_ptr) + (((r4_other % $(256)) * $(128)) + ((r4_other / $(256)) % $(128))), dtype=tl.int1) & (~ r4_row_values)) | (((tl.load($(vscatter_ptr) + (((r4_other % $(256)) * $(128)) + ((r4_other / $(256)) % $(128))), dtype=tl.int1) & r4_row_values) | ((~ tl.load($(vscatter_ptr) + (((r4_other % $(256)) * $(128)) + ((r4_other / $(256)) % $(128))), dtype=tl.int1)) & (~ r4_row_values))) & (r4_other < r4_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r4_selected = r4_rank == tl.cast(r4_z[:, None], tl.int64)
    r4_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r4_cutoff in range($(32768)) {
      r4_value = r4_value + tl.cast(tl.sum(r4_selected & (r4_lane[None, :] > r4_cutoff), axis=1), tl.int64)
    }
    r4_value = tl.broadcast_to(r4_value, [$(32768)])
    tl.store($(vsort_index_ptr) + r4_z, r4_value)
  }

def blockOriginal40 := (stageOriginal4.surfaceBody.drop 0).take 4
def loopOriginal40 : List ComputeStmt :=
  match (stageOriginal4.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal41 := (stageOriginal4.surfaceBody.drop 5).take 2
def loopOriginal41 : List ComputeStmt :=
  match (stageOriginal4.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal42 := (stageOriginal4.surfaceBody.drop 8).take 2
theorem piecesOriginal4 : stageOriginal4.surfaceBody = blockOriginal40 ++ [.forRangeDyn "r4_other" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal40] ++ blockOriginal41 ++ [.forRangeDyn "r4_cutoff" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal41] ++ blockOriginal42 := rfl

def stageOriginal5 : ComputeKernel :=
  let vsort_index_ptr : RegionName := "vsort_index"
  let vremainder_ptr : RegionName := "vremainder"
  triton {
    r5_z = tl.arange($(1536))
    r5_value = (tl.load($(vsort_index_ptr) + r5_z, dtype=tl.int64) % tl.full([], $(256), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(1536)])
    tl.store($(vremainder_ptr) + r5_z, r5_value)
  }

def stageOriginal6 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let vremainder_ptr : RegionName := "vremainder"
  let vindex_select_ptr : RegionName := "vindex_select"
  triton {
    r6_z = tl.arange($(3145728))
    r6_value = tl.load($(parameter1_ptr) + (((tl.load($(vremainder_ptr) + ((r6_z / $(2048)) % $(1536)), dtype=tl.int64) % $(256)) * $(2048)) + (r6_z % $(2048))), dtype=tl.bfloat16)
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(3145728)])
    tl.store($(vindex_select_ptr) + r6_z, r6_value)
  }

def stageOriginal7 : ComputeKernel :=
  let vindex_select_ptr : RegionName := "vindex_select"
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  triton {
    r7_z = tl.arange($(3145728))
    r7_value = tl.load($(vindex_select_ptr) + ((((r7_z / $(2048)) % $(1536)) * $(2048)) + (r7_z % $(2048))), dtype=tl.bfloat16)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(3145728)])
    tl.store($(vto_copy_6_ptr) + r7_z, r7_value)
  }

def stageOriginal8 : ComputeKernel :=
  let vscatter_ptr : RegionName := "vscatter"
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  triton {
    r8_z = tl.arange($(32768))
    r8_value = tl.where(tl.load($(vscatter_ptr) + (((r8_z % $(256)) * $(128)) + ((r8_z / $(256)) % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(vto_copy_7_ptr) + r8_z, r8_value)
  }

def stageOriginal9 : ComputeKernel :=
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  let vsort_1_value_ptr : RegionName := "vsort_1_value"
  triton {
    r9_z = tl.arange($(32768))
    r9_lane = tl.arange($(32768))
    r9_row_values = tl.load($(vto_copy_7_ptr) + (r9_lane[None, :] % $(32768)), dtype=tl.int64)
    r9_rank = tl.full([$(32768), $(32768)], $(0), dtype=tl.int64)
    for r9_other in range($(32768)) {
      r9_rank = r9_rank + tl.where(((tl.load($(vto_copy_7_ptr) + (r9_other % $(32768)), dtype=tl.int64) > r9_row_values) | ((tl.load($(vto_copy_7_ptr) + (r9_other % $(32768)), dtype=tl.int64) == r9_row_values) & (r9_other < r9_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r9_selected = r9_rank == tl.cast(r9_z[:, None], tl.int64)
    r9_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r9_cutoff in range($(32768)) {
      r9_value = r9_value + tl.cast(tl.sum(r9_selected & (r9_lane[None, :] > r9_cutoff), axis=1), tl.int64)
    }
    r9_value = tl.load($(vto_copy_7_ptr) + tl.cast(r9_value, tl.uint32), dtype=tl.int64)
    r9_value = tl.broadcast_to(r9_value, [$(32768)])
    tl.store($(vsort_1_value_ptr) + r9_z, r9_value)
  }

def blockOriginal90 := (stageOriginal9.surfaceBody.drop 0).take 4
def loopOriginal90 : List ComputeStmt :=
  match (stageOriginal9.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal91 := (stageOriginal9.surfaceBody.drop 5).take 2
def loopOriginal91 : List ComputeStmt :=
  match (stageOriginal9.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal92 := (stageOriginal9.surfaceBody.drop 8).take 3
theorem piecesOriginal9 : stageOriginal9.surfaceBody = blockOriginal90 ++ [.forRangeDyn "r9_other" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal90] ++ blockOriginal91 ++ [.forRangeDyn "r9_cutoff" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal91] ++ blockOriginal92 := rfl

def stageOriginal10 : ComputeKernel :=
  let vto_copy_7_ptr : RegionName := "vto_copy_7"
  let vsort_1_index_ptr : RegionName := "vsort_1_index"
  triton {
    r10_z = tl.arange($(32768))
    r10_lane = tl.arange($(32768))
    r10_row_values = tl.load($(vto_copy_7_ptr) + (r10_lane[None, :] % $(32768)), dtype=tl.int64)
    r10_rank = tl.full([$(32768), $(32768)], $(0), dtype=tl.int64)
    for r10_other in range($(32768)) {
      r10_rank = r10_rank + tl.where(((tl.load($(vto_copy_7_ptr) + (r10_other % $(32768)), dtype=tl.int64) > r10_row_values) | ((tl.load($(vto_copy_7_ptr) + (r10_other % $(32768)), dtype=tl.int64) == r10_row_values) & (r10_other < r10_lane[None, :]))), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r10_selected = r10_rank == tl.cast(r10_z[:, None], tl.int64)
    r10_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r10_cutoff in range($(32768)) {
      r10_value = r10_value + tl.cast(tl.sum(r10_selected & (r10_lane[None, :] > r10_cutoff), axis=1), tl.int64)
    }
    r10_value = tl.broadcast_to(r10_value, [$(32768)])
    tl.store($(vsort_1_index_ptr) + r10_z, r10_value)
  }

def blockOriginal100 := (stageOriginal10.surfaceBody.drop 0).take 4
def loopOriginal100 : List ComputeStmt :=
  match (stageOriginal10.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal101 := (stageOriginal10.surfaceBody.drop 5).take 2
def loopOriginal101 : List ComputeStmt :=
  match (stageOriginal10.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal102 := (stageOriginal10.surfaceBody.drop 8).take 2
theorem piecesOriginal10 : stageOriginal10.surfaceBody = blockOriginal100 ++ [.forRangeDyn "r10_other" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal100] ++ blockOriginal101 ++ [.forRangeDyn "r10_cutoff" (.constNat 0) (.constNat 32768) (.constNat 1) loopOriginal101] ++ blockOriginal102 := rfl

def stageOriginal11 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_8_ptr : RegionName := "vto_copy_8"
  triton {
    r11_z = tl.arange($(524288))
    r11_value = tl.load($(input0_ptr) + ((((r11_z / $(2048)) % $(256)) * $(2048)) + (r11_z % $(2048))), dtype=tl.float64)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(524288)])
    tl.store($(vto_copy_8_ptr) + r11_z, r11_value)
  }

def stageOriginal12 : ComputeKernel :=
  let vto_copy_8_ptr : RegionName := "vto_copy_8"
  let vto_copy_9_ptr : RegionName := "vto_copy_9"
  triton {
    r12_z = tl.arange($(524288))
    r12_value = tl.load($(vto_copy_8_ptr) + ((((r12_z / $(2048)) % $(256)) * $(2048)) + (r12_z % $(2048))), dtype=tl.bfloat16)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(524288)])
    tl.store($(vto_copy_9_ptr) + r12_z, r12_value)
  }

def stageOriginal13 : ComputeKernel :=
  let vremainder_ptr : RegionName := "vremainder"
  let vto_copy_9_ptr : RegionName := "vto_copy_9"
  let vgather_ptr : RegionName := "vgather"
  triton {
    r13_z = tl.arange($(3145728))
    r13_value = tl.load($(vto_copy_9_ptr) + (((tl.load($(vremainder_ptr) + ((r13_z / $(2048)) % $(1536)), dtype=tl.int64) % $(256)) * $(2048)) + (r13_z % $(2048))), dtype=tl.float32)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(3145728)])
    tl.store($(vgather_ptr) + r13_z, r13_value)
  }

def stageOriginal14 : ComputeKernel :=
  let vto_copy_6_ptr : RegionName := "vto_copy_6"
  let vgather_ptr : RegionName := "vgather"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r14_z = tl.arange($(3145728))
    r14_value = (tl.load($(vgather_ptr) + ((((r14_z / $(2048)) % $(1536)) * $(2048)) + (r14_z % $(2048))), dtype=tl.float32) * tl.load($(vto_copy_6_ptr) + ((((r14_z / $(2048)) % $(1536)) * $(2048)) + (r14_z % $(2048))), dtype=tl.float32))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(3145728)])
    tl.store($(vmul_1_ptr) + r14_z, r14_value)
  }

def stageOriginal15 : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vsum_3_ptr : RegionName := "vsum_3"
  triton {
    r15_z = tl.arange($(1536))
    r15_lane = tl.arange($(2048))
    r15_value = tl.sum(tl.load($(vmul_1_ptr) + ((r15_z[:, None] * $(2048)) + r15_lane[None, :]), dtype=tl.float32), axis=1)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(1536)])
    tl.store($(vsum_3_ptr) + r15_z, r15_value)
  }

def stageOriginal16 : ComputeKernel :=
  let vsort_1_index_ptr : RegionName := "vsort_1_index"
  let vsum_3_ptr : RegionName := "vsum_3"
  let vindex_put_ptr : RegionName := "vindex_put"
  triton {
    r16_z = tl.arange($(32768))
    r16_value = 0.0
    for r16_lane in range($(1536)) {
      r16_value = tl.where(tl.load($(vsort_1_index_ptr) + (r16_lane % $(32768)), dtype=tl.int64) == r16_z, r16_value + tl.load($(vsum_3_ptr) + r16_lane, dtype=tl.float32), r16_value)
    }
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(32768)])
    tl.store($(vindex_put_ptr) + r16_z, r16_value)
  }

def blockOriginal160 := (stageOriginal16.surfaceBody.drop 0).take 2
def loopOriginal160 : List ComputeStmt :=
  match (stageOriginal16.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockOriginal161 := (stageOriginal16.surfaceBody.drop 3).take 3
theorem piecesOriginal16 : stageOriginal16.surfaceBody = blockOriginal160 ++ [.forRangeDyn "r16_lane" (.constNat 0) (.constNat 1536) (.constNat 1) loopOriginal160] ++ blockOriginal161 := rfl

def stageOriginal17 : ComputeKernel :=
  let vindex_put_ptr : RegionName := "vindex_put"
  let vto_copy_10_ptr : RegionName := "vto_copy_10"
  triton {
    r17_z = tl.arange($(32768))
    r17_value = tl.load($(vindex_put_ptr) + (((r17_z % $(128)) * $(256)) + ((r17_z / $(128)) % $(256))), dtype=tl.float32)
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(32768)])
    tl.store($(vto_copy_10_ptr) + r17_z, r17_value)
  }

def stageOriginal18 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_10_ptr : RegionName := "vto_copy_10"
  triton {
    z = tl.arange($(32768))
    value = tl.load($(vto_copy_10_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(32768)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.Kernels.original.surfaceBody =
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
  stageOriginal18.surfaceBody := rfl

#axiomsClean original_source

abbrev stageCandidate0 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate0

def blockCandidate00 := (stageCandidate0.surfaceBody.drop 0).take 4
def loopCandidate00 : List ComputeStmt :=
  match (stageCandidate0.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate01 := (stageCandidate0.surfaceBody.drop 5).take 2
def loopCandidate01 : List ComputeStmt :=
  match (stageCandidate0.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate02 := (stageCandidate0.surfaceBody.drop 8).take 4
theorem piecesCandidate0 : stageCandidate0.surfaceBody = blockCandidate00 ++ [.forRangeDyn "r0_other" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate00] ++ blockCandidate01 ++ [.forRangeDyn "r0_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate01] ++ blockCandidate02 := rfl

abbrev stageCandidate1 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate1

def blockCandidate10 := (stageCandidate1.surfaceBody.drop 0).take 4
def loopCandidate10 : List ComputeStmt :=
  match (stageCandidate1.surfaceBody.drop 4).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate11 := (stageCandidate1.surfaceBody.drop 5).take 2
def loopCandidate11 : List ComputeStmt :=
  match (stageCandidate1.surfaceBody.drop 7).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate12 := (stageCandidate1.surfaceBody.drop 8).take 2
theorem piecesCandidate1 : stageCandidate1.surfaceBody = blockCandidate10 ++ [.forRangeDyn "r1_other" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate10] ++ blockCandidate11 ++ [.forRangeDyn "r1_cutoff" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate11] ++ blockCandidate12 := rfl

abbrev stageCandidate2 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate2

def blockCandidate20 := (stageCandidate2.surfaceBody.drop 0).take 2
def loopCandidate20 : List ComputeStmt :=
  match (stageCandidate2.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate21 := (stageCandidate2.surfaceBody.drop 3).take 2
theorem piecesCandidate2 : stageCandidate2.surfaceBody = blockCandidate20 ++ [.forRangeDyn "r2_lane" (.constNat 0) (.constNat 6) (.constNat 1) loopCandidate20] ++ blockCandidate21 := rfl

def stageCandidate3 : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r3_z = tl.arange($(32768))
    r3_value = tl.where(tl.load($(candidate_vscatter_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(32768)])
    tl.store($(candidate_vto_copy_1_ptr) + r3_z, r3_value)
  }

def stageCandidate4 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r4_z = tl.arange($(32768))
    r4_value = (tl.load($(candidate_vto_copy_1_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(32768)])
    tl.store($(candidate_vto_copy_2_ptr) + r4_z, r4_value)
  }

def stageCandidate5 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r5_z = tl.arange($(32768))
    r5_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r5_z / $(128)) % $(256)) * $(128)) + (r5_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(32768)])
    tl.store($(candidate_vto_copy_3_ptr) + r5_z, r5_value)
  }

def stageCandidate6 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    r6_z = tl.arange($(128))
    r6_value = tl.full([$(128)], $(0), dtype=tl.int64)
    for r6_lane in range($(256)) {
      r6_value = r6_value + tl.load($(candidate_vto_copy_3_ptr) + ((r6_lane * $(128)) + r6_z), dtype=tl.int64)
    }
    r6_value = tl.broadcast_to(r6_value, [$(128)])
    tl.store($(candidate_vsum_2_ptr) + r6_z, r6_value)
  }

def blockCandidate60 := (stageCandidate6.surfaceBody.drop 0).take 2
def loopCandidate60 : List ComputeStmt :=
  match (stageCandidate6.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate61 := (stageCandidate6.surfaceBody.drop 3).take 2
theorem piecesCandidate6 : stageCandidate6.surfaceBody = blockCandidate60 ++ [.forRangeDyn "r6_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate60] ++ blockCandidate61 := rfl

def stageCandidate7 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  triton {
    r7_z = tl.arange($(128))
    r7_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(128)])
    for r7_lane in range($(128)) {
      r7_value = tl.where(r7_lane <= r7_z, (r7_value + tl.load($(candidate_vsum_2_ptr) + (r7_lane % $(128)), dtype=tl.int64)), r7_value)
    }
    r7_value = tl.broadcast_to(r7_value, [$(128)])
    tl.store($(candidate_vcumsum_ptr) + r7_z, r7_value)
  }

def blockCandidate70 := (stageCandidate7.surfaceBody.drop 0).take 2
def loopCandidate70 : List ComputeStmt :=
  match (stageCandidate7.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate71 := (stageCandidate7.surfaceBody.drop 3).take 2
theorem piecesCandidate7 : stageCandidate7.surfaceBody = blockCandidate70 ++ [.forRangeDyn "r7_lane" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate70] ++ blockCandidate71 := rfl

def stageCandidate8 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r8_z = tl.arange($(128))
    r8_value = (tl.load($(candidate_vcumsum_ptr) + r8_z, dtype=tl.int64) - tl.load($(candidate_vsum_2_ptr) + r8_z, dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(128)])
    tl.store($(candidate_vsub_ptr) + r8_z, r8_value)
  }

def stageCandidate9 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r9_z = tl.arange($(32768))
    r9_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r9_z / $(128)) % $(256)) * $(128)) + (r9_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(32768)])
    tl.store($(candidate_vto_copy_4_ptr) + r9_z, r9_value)
  }

def stageCandidate10 : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vcumsum_1_ptr : RegionName := "candidate_vcumsum_1"
  triton {
    r10_z = tl.arange($(32768))
    r10_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(32768)])
    for r10_lane in range($(256)) {
      r10_value = tl.where(r10_lane <= ((r10_z / $(128)) % $(256)), (r10_value + tl.load($(candidate_vto_copy_4_ptr) + (((r10_lane % $(256)) * $(128)) + (r10_z % $(128))), dtype=tl.int64)), r10_value)
    }
    r10_value = tl.broadcast_to(r10_value, [$(32768)])
    tl.store($(candidate_vcumsum_1_ptr) + r10_z, r10_value)
  }

def blockCandidate100 := (stageCandidate10.surfaceBody.drop 0).take 2
def loopCandidate100 : List ComputeStmt :=
  match (stageCandidate10.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate101 := (stageCandidate10.surfaceBody.drop 3).take 2
theorem piecesCandidate10 : stageCandidate10.surfaceBody = blockCandidate100 ++ [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate100] ++ blockCandidate101 := rfl

def stageCandidate11 : ComputeKernel :=
  let candidate_vcumsum_1_ptr : RegionName := "candidate_vcumsum_1"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r11_z = tl.arange($(32768))
    r11_value = (tl.load($(candidate_vcumsum_1_ptr) + ((((r11_z / $(128)) % $(256)) * $(128)) + (r11_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(32768)])
    tl.store($(candidate_vsub_1_ptr) + r11_z, r11_value)
  }

def stageCandidate12 : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r12_z = tl.arange($(32768))
    r12_value = (tl.load($(candidate_vsub_1_ptr) + ((((r12_z / $(128)) % $(256)) * $(128)) + (r12_z % $(128))), dtype=tl.int64) + tl.load($(candidate_vsub_ptr) + (r12_z % $(128)), dtype=tl.int64))
    r12_value = tl.broadcast_to(r12_value, [$(32768)])
    tl.store($(candidate_vadd_ptr) + r12_z, r12_value)
  }

def stageCandidate13 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r13_z = tl.arange($(32768))
    r13_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r13_z / $(128)) % $(256)) * $(128)) + (r13_z % $(128))), dtype=tl.int1), tl.load($(candidate_vadd_ptr) + ((((r13_z / $(128)) % $(256)) * $(128)) + (r13_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r13_value = tl.broadcast_to(r13_value, [$(32768)])
    tl.store($(candidate_vwhere_ptr) + r13_z, r13_value)
  }

def stageCandidate14 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r14_z = tl.arange($(32768))
    r14_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_ptr) + ((((r14_z / $(128)) % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64), tl.full([], $(1536), dtype=tl.int64))
    r14_value = tl.broadcast_to(r14_value, [$(32768)])
    tl.store($(candidate_vwhere_1_ptr) + r14_z, r14_value)
  }

def stageCandidate15 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  triton {
    r15_z = tl.arange($(67108864))
    r15_value = tl.where(tl.load($(candidate_vto_copy_2_ptr) + ((((r15_z / $(262144)) % $(256)) * $(128)) + ((r15_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(parameter1_ptr) + ((((r15_z / $(262144)) % $(256)) * $(2048)) + (r15_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(67108864)])
    tl.store($(candidate_vwhere_2_ptr) + r15_z, r15_value)
  }

def stageCandidate16 : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r16_z = tl.arange($(3147776))
    r16_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(3147776)])
    for r16_lane in range($(32768)) {
      r16_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r16_lane / $(128)) % $(256)) * $(128)) + (r16_lane % $(128))), dtype=tl.int64) == tl.cast(((r16_z / $(2048)) % $(1537)), tl.int64), (r16_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r16_lane * $(2048)) + (r16_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r16_lane % $(128)) * $(2048)) + (r16_z % $(2048))), dtype=tl.bfloat16)), r16_value)
    }
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(3147776)])
    tl.store($(candidate_vscatter_add_ptr) + r16_z, r16_value)
  }

def blockCandidate160 := (stageCandidate16.surfaceBody.drop 0).take 2
def loopCandidate160 : List ComputeStmt :=
  match (stageCandidate16.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate161 := (stageCandidate16.surfaceBody.drop 3).take 3
theorem piecesCandidate16 : stageCandidate16.surfaceBody = blockCandidate160 ++ [.forRangeDyn "r16_lane" (.constNat 0) (.constNat 32768) (.constNat 1) loopCandidate160] ++ blockCandidate161 := rfl

def stageCandidate17 : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r17_z = tl.arange($(32768))
    r17_value = (tl.load($(candidate_vwhere_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int64) >= tl.full([], $(0), dtype=tl.int64))
    r17_value = tl.broadcast_to(r17_value, [$(32768)])
    tl.store($(candidate_vge_ptr) + r17_z, r17_value)
  }

def stageCandidate18 : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r18_z = tl.arange($(32768))
    r18_value = tl.maximum(tl.load($(candidate_vwhere_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r18_value = tl.broadcast_to(r18_value, [$(32768)])
    tl.store($(candidate_vclamp_min_ptr) + r18_z, r18_value)
  }

def stageCandidate19 : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r19_z = tl.arange($(67108864))
    r19_value = tl.load($(candidate_vscatter_add_ptr) + (((tl.load($(candidate_vclamp_min_ptr) + ((((((r19_z / $(2048)) % $(32768)) / $(128)) % $(256)) * $(128)) + (((r19_z / $(2048)) % $(32768)) % $(128))), dtype=tl.int64) % $(1537)) * $(2048)) + (r19_z % $(2048))), dtype=tl.bfloat16)
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(67108864)])
    tl.store($(candidate_vindex_ptr) + r19_z, r19_value)
  }

def stageCandidate20 : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r20_z = tl.arange($(67108864))
    r20_value = tl.load($(candidate_vindex_ptr) + ((((r20_z / $(262144)) % $(256)) * $(262144)) + (((r20_z / $(2048)) % $(128)) * $(2048)) + (r20_z % $(2048))), dtype=tl.bfloat16)
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(67108864)])
    tl.store($(candidate_vto_copy_5_ptr) + r20_z, r20_value)
  }

def stageCandidate21 : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  triton {
    r21_z = tl.arange($(67108864))
    r21_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r21_z / $(262144)) % $(256)) * $(128)) + ((r21_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_5_ptr) + ((((r21_z / $(262144)) % $(256)) * $(262144)) + (((r21_z / $(2048)) % $(128)) * $(2048)) + (r21_z % $(2048))), dtype=tl.float32), 0.0)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(67108864)])
    tl.store($(candidate_vwhere_3_ptr) + r21_z, r21_value)
  }

def stageCandidate22 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r22_z = tl.arange($(524288))
    r22_value = tl.load($(input0_ptr) + ((((r22_z / $(2048)) % $(256)) * $(2048)) + (r22_z % $(2048))), dtype=tl.float64)
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(524288)])
    tl.store($(candidate_vto_copy_8_ptr) + r22_z, r22_value)
  }

def stageCandidate23 : ComputeKernel :=
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  triton {
    r23_z = tl.arange($(524288))
    r23_value = tl.load($(candidate_vto_copy_8_ptr) + ((((r23_z / $(2048)) % $(256)) * $(2048)) + (r23_z % $(2048))), dtype=tl.bfloat16)
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(524288)])
    tl.store($(candidate_vto_copy_9_ptr) + r23_z, r23_value)
  }

def stageCandidate24 : ComputeKernel :=
  let candidate_vwhere_3_ptr : RegionName := "candidate_vwhere_3"
  let candidate_vto_copy_9_ptr : RegionName := "candidate_vto_copy_9"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r24_z = tl.arange($(67108864))
    r24_value = (tl.load($(candidate_vto_copy_9_ptr) + ((((r24_z / $(262144)) % $(256)) * $(2048)) + (r24_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vwhere_3_ptr) + ((((r24_z / $(262144)) % $(256)) * $(262144)) + (((r24_z / $(2048)) % $(128)) * $(2048)) + (r24_z % $(2048))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(67108864)])
    tl.store($(candidate_vmul_1_ptr) + r24_z, r24_value)
  }

def stageCandidate25 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  triton {
    r25_z = tl.arange($(32768))
    r25_lane = tl.arange($(2048))
    r25_value = tl.sum(tl.load($(candidate_vmul_1_ptr) + ((((r25_z[:, None] / $(128)) % $(256)) * $(262144)) + ((r25_z[:, None] % $(128)) * $(2048)) + r25_lane[None, :]), dtype=tl.float32), axis=1)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(32768)])
    tl.store($(candidate_vsum_4_ptr) + r25_z, r25_value)
  }

def stageCandidate26 : ComputeKernel :=
  let candidate_vsum_4_ptr : RegionName := "candidate_vsum_4"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  triton {
    r26_z = tl.arange($(32768))
    r26_value = tl.load($(candidate_vsum_4_ptr) + ((((r26_z / $(128)) % $(256)) * $(128)) + (r26_z % $(128))), dtype=tl.float32)
    r26_value = r26_value.to(tl.bfloat16)
    r26_value = tl.broadcast_to(r26_value, [$(32768)])
    tl.store($(candidate_vto_copy_10_ptr) + r26_z, r26_value)
  }

def stageCandidate27 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  triton {
    z = tl.arange($(32768))
    value = tl.load($(candidate_vto_copy_10_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(32768)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_fused_unpermute_dmerging_probs.Kernels.candidate.surfaceBody =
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
  stageCandidate22.surfaceBody ++
  stageCandidate23.surfaceBody ++
  stageCandidate24.surfaceBody ++
  stageCandidate25.surfaceBody ++
  stageCandidate26.surfaceBody ++
  stageCandidate27.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.FusedDMergingPair
