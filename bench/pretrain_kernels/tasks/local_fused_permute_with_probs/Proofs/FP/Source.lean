import bench.pretrain_kernels.tasks.local_fused_permute_with_probs.Kernels
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.DenseTile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Source

namespace VeriTile.Triton.FP.FusedWeightedPair
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

abbrev stageOriginal0 := VeriTile.Triton.FP.PermuteProbabilityPair.stageOriginal0

abbrev stageOriginal1 := VeriTile.Triton.FP.PermuteProbabilityPair.stageOriginal1

theorem original_source : VeriTile.Bench.PretrainKernels.local_fused_permute_with_probs.Kernels.original.surfaceBody =
  stageOriginal0.surfaceBody ++
  stageOriginal1.surfaceBody := rfl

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

abbrev stageCandidate3 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate3

abbrev stageCandidate4 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate4

def blockCandidate40 := (stageCandidate4.surfaceBody.drop 0).take 2
def loopCandidate40 : List ComputeStmt :=
  match (stageCandidate4.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate41 := (stageCandidate4.surfaceBody.drop 3).take 3
theorem piecesCandidate4 : stageCandidate4.surfaceBody = blockCandidate40 ++ [.forRangeDyn "r4_lane" (.constNat 0) (.constNat 6) (.constNat 1) loopCandidate40] ++ blockCandidate41 := rfl

abbrev stageCandidate5 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate5

abbrev stageCandidate6 := VeriTile.Triton.FP.PermuteProbabilityPair.stageCandidate6

def stageCandidate7 : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r7_z = tl.arange($(32768))
    r7_value = tl.where(tl.load($(candidate_vscatter_ptr) + ((((r7_z / $(128)) % $(256)) * $(128)) + (r7_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(32768)])
    tl.store($(candidate_vto_copy_2_ptr) + r7_z, r7_value)
  }

def stageCandidate8 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r8_z = tl.arange($(32768))
    r8_value = (tl.load($(candidate_vto_copy_2_ptr) + ((((r8_z / $(128)) % $(256)) * $(128)) + (r8_z % $(128))), dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(candidate_vto_copy_3_ptr) + r8_z, r8_value)
  }

def stageCandidate9 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  triton {
    r9_z = tl.arange($(32768))
    r9_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r9_z / $(128)) % $(256)) * $(128)) + (r9_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(32768)])
    tl.store($(candidate_vto_copy_4_ptr) + r9_z, r9_value)
  }

def stageCandidate10 : ComputeKernel :=
  let candidate_vto_copy_4_ptr : RegionName := "candidate_vto_copy_4"
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  triton {
    r10_z = tl.arange($(128))
    r10_value = tl.full([$(128)], $(0), dtype=tl.int64)
    for r10_lane in range($(256)) {
      r10_value = r10_value + tl.load($(candidate_vto_copy_4_ptr) + ((r10_lane * $(128)) + r10_z), dtype=tl.int64)
    }
    r10_value = tl.broadcast_to(r10_value, [$(128)])
    tl.store($(candidate_vsum_2_ptr) + r10_z, r10_value)
  }

def blockCandidate100 := (stageCandidate10.surfaceBody.drop 0).take 2
def loopCandidate100 : List ComputeStmt :=
  match (stageCandidate10.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate101 := (stageCandidate10.surfaceBody.drop 3).take 2
theorem piecesCandidate10 : stageCandidate10.surfaceBody = blockCandidate100 ++ [.forRangeDyn "r10_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate100] ++ blockCandidate101 := rfl

def stageCandidate11 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  triton {
    r11_z = tl.arange($(128))
    r11_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(128)])
    for r11_lane in range($(128)) {
      r11_value = tl.where(r11_lane <= r11_z, (r11_value + tl.load($(candidate_vsum_2_ptr) + (r11_lane % $(128)), dtype=tl.int64)), r11_value)
    }
    r11_value = tl.broadcast_to(r11_value, [$(128)])
    tl.store($(candidate_vcumsum_ptr) + r11_z, r11_value)
  }

def blockCandidate110 := (stageCandidate11.surfaceBody.drop 0).take 2
def loopCandidate110 : List ComputeStmt :=
  match (stageCandidate11.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate111 := (stageCandidate11.surfaceBody.drop 3).take 2
theorem piecesCandidate11 : stageCandidate11.surfaceBody = blockCandidate110 ++ [.forRangeDyn "r11_lane" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate110] ++ blockCandidate111 := rfl

def stageCandidate12 : ComputeKernel :=
  let candidate_vsum_2_ptr : RegionName := "candidate_vsum_2"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r12_z = tl.arange($(128))
    r12_value = (tl.load($(candidate_vcumsum_ptr) + r12_z, dtype=tl.int64) - tl.load($(candidate_vsum_2_ptr) + r12_z, dtype=tl.int64))
    r12_value = tl.broadcast_to(r12_value, [$(128)])
    tl.store($(candidate_vsub_ptr) + r12_z, r12_value)
  }

def stageCandidate13 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r13_z = tl.arange($(32768))
    r13_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r13_z / $(128)) % $(256)) * $(128)) + (r13_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r13_value = tl.broadcast_to(r13_value, [$(32768)])
    tl.store($(candidate_vto_copy_5_ptr) + r13_z, r13_value)
  }

def stageCandidate14 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vcumsum_1_ptr : RegionName := "candidate_vcumsum_1"
  triton {
    r14_z = tl.arange($(32768))
    r14_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(32768)])
    for r14_lane in range($(256)) {
      r14_value = tl.where(r14_lane <= ((r14_z / $(128)) % $(256)), (r14_value + tl.load($(candidate_vto_copy_5_ptr) + (((r14_lane % $(256)) * $(128)) + (r14_z % $(128))), dtype=tl.int64)), r14_value)
    }
    r14_value = tl.broadcast_to(r14_value, [$(32768)])
    tl.store($(candidate_vcumsum_1_ptr) + r14_z, r14_value)
  }

def blockCandidate140 := (stageCandidate14.surfaceBody.drop 0).take 2
def loopCandidate140 : List ComputeStmt :=
  match (stageCandidate14.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate141 := (stageCandidate14.surfaceBody.drop 3).take 2
theorem piecesCandidate14 : stageCandidate14.surfaceBody = blockCandidate140 ++ [.forRangeDyn "r14_lane" (.constNat 0) (.constNat 256) (.constNat 1) loopCandidate140] ++ blockCandidate141 := rfl

def stageCandidate15 : ComputeKernel :=
  let candidate_vcumsum_1_ptr : RegionName := "candidate_vcumsum_1"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r15_z = tl.arange($(32768))
    r15_value = (tl.load($(candidate_vcumsum_1_ptr) + ((((r15_z / $(128)) % $(256)) * $(128)) + (r15_z % $(128))), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r15_value = tl.broadcast_to(r15_value, [$(32768)])
    tl.store($(candidate_vsub_1_ptr) + r15_z, r15_value)
  }

def stageCandidate16 : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r16_z = tl.arange($(32768))
    r16_value = (tl.load($(candidate_vsub_1_ptr) + ((((r16_z / $(128)) % $(256)) * $(128)) + (r16_z % $(128))), dtype=tl.int64) + tl.load($(candidate_vsub_ptr) + (r16_z % $(128)), dtype=tl.int64))
    r16_value = tl.broadcast_to(r16_value, [$(32768)])
    tl.store($(candidate_vadd_ptr) + r16_z, r16_value)
  }

def stageCandidate17 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r17_z = tl.arange($(32768))
    r17_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int1), tl.load($(candidate_vadd_ptr) + ((((r17_z / $(128)) % $(256)) * $(128)) + (r17_z % $(128))), dtype=tl.int64), (-tl.full([], $(1), dtype=tl.int64)))
    r17_value = tl.broadcast_to(r17_value, [$(32768)])
    tl.store($(candidate_vwhere_ptr) + r17_z, r17_value)
  }

def stageCandidate18 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r18_z = tl.arange($(32768))
    r18_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int1), tl.load($(candidate_vwhere_ptr) + ((((r18_z / $(128)) % $(256)) * $(128)) + (r18_z % $(128))), dtype=tl.int64), tl.full([], $(1536), dtype=tl.int64))
    r18_value = tl.broadcast_to(r18_value, [$(32768)])
    tl.store($(candidate_vwhere_1_ptr) + r18_z, r18_value)
  }

def stageCandidate19 : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  triton {
    r19_z = tl.arange($(67108864))
    r19_value = tl.where(tl.load($(candidate_vto_copy_3_ptr) + ((((r19_z / $(262144)) % $(256)) * $(128)) + ((r19_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_1_ptr) + ((((r19_z / $(262144)) % $(256)) * $(2048)) + (r19_z % $(2048))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(67108864)])
    tl.store($(candidate_vwhere_2_ptr) + r19_z, r19_value)
  }

def stageCandidate20 : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r20_z = tl.arange($(3147776))
    r20_value = tl.broadcast_to(tl.cast(0.0, tl.bfloat16), [$(3147776)])
    for r20_lane in range($(32768)) {
      r20_value = tl.where(tl.load($(candidate_vwhere_1_ptr) + ((((r20_lane / $(128)) % $(256)) * $(128)) + (r20_lane % $(128))), dtype=tl.int64) == tl.cast(((r20_z / $(2048)) % $(1537)), tl.int64), (r20_value + tl.load($(candidate_vwhere_2_ptr) + ((((((r20_lane * $(2048)) + (r20_z % $(2048))) / $(262144)) % $(256)) * $(262144)) + ((r20_lane % $(128)) * $(2048)) + (r20_z % $(2048))), dtype=tl.bfloat16)), r20_value)
    }
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(3147776)])
    tl.store($(candidate_vscatter_add_ptr) + r20_z, r20_value)
  }

def blockCandidate200 := (stageCandidate20.surfaceBody.drop 0).take 2
def loopCandidate200 : List ComputeStmt :=
  match (stageCandidate20.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate201 := (stageCandidate20.surfaceBody.drop 3).take 3
theorem piecesCandidate20 : stageCandidate20.surfaceBody = blockCandidate200 ++ [.forRangeDyn "r20_lane" (.constNat 0) (.constNat 32768) (.constNat 1) loopCandidate200] ++ blockCandidate201 := rfl

def stageCandidate21 : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r21_z = tl.arange($(32768))
    r21_value = (tl.load($(candidate_vwhere_ptr) + ((((r21_z / $(128)) % $(256)) * $(128)) + (r21_z % $(128))), dtype=tl.int64) >= tl.full([], $(0), dtype=tl.int64))
    r21_value = tl.broadcast_to(r21_value, [$(32768)])
    tl.store($(candidate_vge_ptr) + r21_z, r21_value)
  }

def stageCandidate22 : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r22_z = tl.arange($(32768))
    r22_value = tl.maximum(tl.load($(candidate_vwhere_ptr) + ((((r22_z / $(128)) % $(256)) * $(128)) + (r22_z % $(128))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r22_value = tl.broadcast_to(r22_value, [$(32768)])
    tl.store($(candidate_vclamp_min_ptr) + r22_z, r22_value)
  }

def stageCandidate23 : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  triton {
    r23_z = tl.arange($(67108864))
    r23_value = tl.load($(candidate_vscatter_add_ptr) + (((tl.load($(candidate_vclamp_min_ptr) + ((((((r23_z / $(2048)) % $(32768)) / $(128)) % $(256)) * $(128)) + (((r23_z / $(2048)) % $(32768)) % $(128))), dtype=tl.int64) % $(1537)) * $(2048)) + (r23_z % $(2048))), dtype=tl.bfloat16)
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(67108864)])
    tl.store($(candidate_vindex_ptr) + r23_z, r23_value)
  }

def stageCandidate24 : ComputeKernel :=
  let candidate_vindex_ptr : RegionName := "candidate_vindex"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r24_z = tl.arange($(67108864))
    r24_value = tl.load($(candidate_vindex_ptr) + ((((r24_z / $(262144)) % $(256)) * $(262144)) + (((r24_z / $(2048)) % $(128)) * $(2048)) + (r24_z % $(2048))), dtype=tl.bfloat16)
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(67108864)])
    tl.store($(candidate_vto_copy_6_ptr) + r24_z, r24_value)
  }

def stageCandidate25 : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  triton {
    r25_z = tl.arange($(67108864))
    r25_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r25_z / $(262144)) % $(256)) * $(128)) + ((r25_z / $(2048)) % $(128))), dtype=tl.int1), tl.load($(candidate_vto_copy_6_ptr) + ((((r25_z / $(262144)) % $(256)) * $(262144)) + (((r25_z / $(2048)) % $(128)) * $(2048)) + (r25_z % $(2048))), dtype=tl.float32), 0.0)
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(67108864)])
    tl.store($(candidate_vwhere_4_ptr) + r25_z, r25_value)
  }

def stageCandidate26 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r26_z = tl.arange($(32768))
    r26_value = tl.load($(candidate_vto_copy_ptr) + ((((r26_z / $(128)) % $(256)) * $(128)) + (r26_z % $(128))), dtype=tl.bfloat16)
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(32768)])
    tl.store($(candidate_vto_copy_7_ptr) + r26_z, r26_value)
  }

def stageCandidate27 : ComputeKernel :=
  let candidate_vwhere_4_ptr : RegionName := "candidate_vwhere_4"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r27_z = tl.arange($(67108864))
    r27_value = (tl.load($(candidate_vwhere_4_ptr) + ((((r27_z / $(262144)) % $(256)) * $(262144)) + (((r27_z / $(2048)) % $(128)) * $(2048)) + (r27_z % $(2048))), dtype=tl.float32) * tl.load($(candidate_vto_copy_7_ptr) + ((((r27_z / $(262144)) % $(256)) * $(128)) + ((r27_z / $(2048)) % $(128))), dtype=tl.float32))
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(67108864)])
    tl.store($(candidate_vmul_ptr) + r27_z, r27_value)
  }

def stageCandidate28 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  triton {
    r28_z = tl.arange($(524288))
    r28_lane = tl.arange($(128))
    r28_value = tl.sum(tl.load($(candidate_vmul_ptr) + ((((r28_z[:, None] / $(2048)) % $(256)) * $(262144)) + (r28_lane[None, :] * $(2048)) + (r28_z[:, None] % $(2048))), dtype=tl.float32), axis=1)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(524288)])
    tl.store($(candidate_vsum_3_ptr) + r28_z, r28_value)
  }

def stageCandidate29 : ComputeKernel :=
  let candidate_vsum_3_ptr : RegionName := "candidate_vsum_3"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    r29_z = tl.arange($(524288))
    r29_value = tl.load($(candidate_vsum_3_ptr) + ((((r29_z / $(2048)) % $(256)) * $(2048)) + (r29_z % $(2048))), dtype=tl.float32)
    r29_value = r29_value.to(tl.bfloat16)
    r29_value = tl.broadcast_to(r29_value, [$(524288)])
    tl.store($(candidate_vto_copy_8_ptr) + r29_z, r29_value)
  }

def stageCandidate30 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_8_ptr : RegionName := "candidate_vto_copy_8"
  triton {
    z = tl.arange($(524288))
    value = tl.load($(candidate_vto_copy_8_ptr) + ((((z / $(2048)) % $(256)) * $(2048)) + (z % $(2048))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_fused_permute_with_probs.Kernels.candidate.surfaceBody =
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
  stageCandidate27.surfaceBody ++
  stageCandidate28.surfaceBody ++
  stageCandidate29.surfaceBody ++
  stageCandidate30.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.FusedWeightedPair
