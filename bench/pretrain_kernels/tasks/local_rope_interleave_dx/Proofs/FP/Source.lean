import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Kernels
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.DenseTile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Source

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def stageOriginal0 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(64))
    r0_value = tl.toReal((tl.cast(r0_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(64)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

def stageOriginal1 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r1_z = tl.arange($(64))
    r1_value = (tl.load($(vto_copy_ptr) + r1_z, dtype=tl.float32) / 128.0)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(64)])
    tl.store($(vdiv_ptr) + r1_z, r1_value)
  }

def stageOriginal2 : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let vpow_1_ptr : RegionName := "vpow_1"
  triton {
    r2_z = tl.arange($(64))
    r2_value = tl.extra.cuda.libdevice.pow($(10000), tl.load($(vdiv_ptr) + r2_z, dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(64)])
    tl.store($(vpow_1_ptr) + r2_z, r2_value)
  }

def stageOriginal3 : ComputeKernel :=
  let vpow_1_ptr : RegionName := "vpow_1"
  let vreciprocal_ptr : RegionName := "vreciprocal"
  triton {
    r3_z = tl.arange($(64))
    r3_value = 1.0 / tl.load($(vpow_1_ptr) + r3_z, dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(64)])
    tl.store($(vreciprocal_ptr) + r3_z, r3_value)
  }

def stageOriginal4 : ComputeKernel :=
  let vreciprocal_ptr : RegionName := "vreciprocal"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r4_z = tl.arange($(64))
    r4_value = (tl.load($(vreciprocal_ptr) + r4_z, dtype=tl.float32) * 1.0)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(64)])
    tl.store($(vmul_ptr) + r4_z, r4_value)
  }

def stageOriginal5 : ComputeKernel :=
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r5_z = tl.arange($(128))
    r5_value = tl.toReal(tl.cast(r5_z, tl.int64))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(128)])
    tl.store($(vto_copy_2_ptr) + r5_z, r5_value)
  }

def stageOriginal6 : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  let vbmm_ptr : RegionName := "vbmm"
  triton {
    r6_row = tl.arange($(64))
    r6_col = tl.arange($(128))
    r6_lane = tl.arange($(1))
    for r6_group in range($(1)) {
      r6_left = tl.load($(vmul_ptr) + ((r6_row[:, None] + r6_lane[None, :]) % $(64)), dtype=tl.float32)
      r6_right = tl.load($(vto_copy_2_ptr) + (((r6_lane[:, None] * $(128)) + r6_col[None, :]) % $(128)), dtype=tl.float32)
      r6_value = tl.dot(r6_left, r6_right)
      r6_value = r6_value.to(tl.float32)
      tl.store($(vbmm_ptr) + ((r6_group * $(8192)) + (r6_row[:, None] * $(128)) + r6_col[None, :]), r6_value)
    }
  }

def blockOriginal60 := (stageOriginal6.surfaceBody.drop 0).take 3
def loopOriginal60 : List ComputeStmt :=
  match (stageOriginal6.surfaceBody.drop 3).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

theorem piecesOriginal6 : stageOriginal6.surfaceBody = blockOriginal60 ++ [.forRangeDyn "r6_group" (.constNat 0) (.constNat 1) (.constNat 1) loopOriginal60] := rfl

def stageOriginal7 : ComputeKernel :=
  let vbmm_ptr : RegionName := "vbmm"
  let vcat_1_ptr : RegionName := "vcat_1"
  triton {
    r7_z = tl.arange($(16384))
    r7_value = tl.where((r7_z % $(128)) < $(64), tl.load($(vbmm_ptr) + (((((r7_z % $(128)) - $(0)) % $(64)) * $(128)) + ((r7_z / $(128)) % $(128))), dtype=tl.float32), tl.load($(vbmm_ptr) + (((((r7_z % $(128)) - $(64)) % $(64)) * $(128)) + ((r7_z / $(128)) % $(128))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(16384)])
    tl.store($(vcat_1_ptr) + r7_z, r7_value)
  }

def stageOriginal8 : ComputeKernel :=
  let vcat_1_ptr : RegionName := "vcat_1"
  let vcos_ptr : RegionName := "vcos"
  triton {
    r8_z = tl.arange($(16384))
    r8_value = tl.cos(tl.load($(vcat_1_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(16384)])
    tl.store($(vcos_ptr) + r8_z, r8_value)
  }

def stageOriginal9 : ComputeKernel :=
  let vcos_ptr : RegionName := "vcos"
  let vmul_3_ptr : RegionName := "vmul_3"
  triton {
    r9_z = tl.arange($(16384))
    r9_value = (tl.load($(vcos_ptr) + ((((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))), dtype=tl.float32) * 1.0)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(16384)])
    tl.store($(vmul_3_ptr) + r9_z, r9_value)
  }

def stageOriginal10 : ComputeKernel :=
  let vcat_1_ptr : RegionName := "vcat_1"
  let vsin_ptr : RegionName := "vsin"
  triton {
    r10_z = tl.arange($(16384))
    r10_value = tl.sin(tl.load($(vcat_1_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(16384)])
    tl.store($(vsin_ptr) + r10_z, r10_value)
  }

def stageOriginal11 : ComputeKernel :=
  let vsin_ptr : RegionName := "vsin"
  let vmul_4_ptr : RegionName := "vmul_4"
  triton {
    r11_z = tl.arange($(16384))
    r11_value = (tl.load($(vsin_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32) * 1.0)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(16384)])
    tl.store($(vmul_4_ptr) + r11_z, r11_value)
  }

def stageOriginal12 : ComputeKernel :=
  let vmul_3_ptr : RegionName := "vmul_3"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  triton {
    r12_z = tl.arange($(16384))
    r12_value = tl.load($(vmul_3_ptr) + ((((r12_z / $(128)) % $(128)) * $(128)) + (r12_z % $(128))), dtype=tl.float32)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(16384)])
    tl.store($(vto_copy_3_ptr) + r12_z, r12_value)
  }

def stageOriginal13 : ComputeKernel :=
  let vmul_4_ptr : RegionName := "vmul_4"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  triton {
    r13_z = tl.arange($(16384))
    r13_value = tl.load($(vmul_4_ptr) + ((((r13_z / $(128)) % $(128)) * $(128)) + (r13_z % $(128))), dtype=tl.float32)
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(16384)])
    tl.store($(vto_copy_4_ptr) + r13_z, r13_value)
  }

def stageOriginal14 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vmul_13_ptr : RegionName := "vmul_13"
  triton {
    r14_z = tl.arange($(262144))
    r14_value = (tl.load($(input0_ptr) + ((((r14_z / $(131072)) % $(2)) * $(262144)) + (((r14_z / $(8192)) % $(16)) * $(16384)) + (((r14_z / $(64)) % $(128)) * $(128)) + (r14_z % $(64)) + $(64)), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r14_z / $(64)) % $(128)) * $(128)) + (r14_z % $(64))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(262144)])
    tl.store($(vmul_13_ptr) + r14_z, r14_value)
  }

def stageOriginal15 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_14_ptr : RegionName := "vmul_14"
  triton {
    r15_z = tl.arange($(262144))
    r15_value = (tl.load($(input0_ptr) + ((((r15_z / $(131072)) % $(2)) * $(262144)) + (((r15_z / $(8192)) % $(16)) * $(16384)) + (((r15_z / $(64)) % $(128)) * $(128)) + (r15_z % $(64)) + $(64)), dtype=tl.bfloat16) * tl.load($(vto_copy_3_ptr) + ((((r15_z / $(64)) % $(128)) * $(128)) + (r15_z % $(64))), dtype=tl.bfloat16))
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(262144)])
    tl.store($(vmul_14_ptr) + r15_z, r15_value)
  }

def stageOriginal16 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r16_z = tl.arange($(262144))
    r16_value = -tl.load($(input0_ptr) + ((((r16_z / $(131072)) % $(2)) * $(262144)) + (((r16_z / $(8192)) % $(16)) * $(16384)) + (((r16_z / $(64)) % $(128)) * $(128)) + (r16_z % $(64))), dtype=tl.bfloat16)
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(262144)])
    tl.store($(vneg_ptr) + r16_z, r16_value)
  }

def stageOriginal17 : ComputeKernel :=
  let vto_copy_4_ptr : RegionName := "vto_copy_4"
  let vneg_ptr : RegionName := "vneg"
  let vmul_15_ptr : RegionName := "vmul_15"
  triton {
    r17_z = tl.arange($(262144))
    r17_value = (tl.load($(vneg_ptr) + ((((r17_z / $(131072)) % $(2)) * $(131072)) + (((r17_z / $(8192)) % $(16)) * $(8192)) + (((r17_z / $(64)) % $(128)) * $(64)) + (r17_z % $(64))), dtype=tl.bfloat16) * tl.load($(vto_copy_4_ptr) + ((((r17_z / $(64)) % $(128)) * $(128)) + (r17_z % $(64))), dtype=tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(262144)])
    tl.store($(vmul_15_ptr) + r17_z, r17_value)
  }

def stageOriginal18 : ComputeKernel :=
  let vmul_14_ptr : RegionName := "vmul_14"
  let vmul_15_ptr : RegionName := "vmul_15"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r18_z = tl.arange($(262144))
    r18_value = (tl.load($(vmul_14_ptr) + ((((r18_z / $(131072)) % $(2)) * $(131072)) + (((r18_z / $(8192)) % $(16)) * $(8192)) + (((r18_z / $(64)) % $(128)) * $(64)) + (r18_z % $(64))), dtype=tl.bfloat16) + tl.load($(vmul_15_ptr) + ((((r18_z / $(131072)) % $(2)) * $(131072)) + (((r18_z / $(8192)) % $(16)) * $(8192)) + (((r18_z / $(64)) % $(128)) * $(64)) + (r18_z % $(64))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(262144)])
    tl.store($(vadd_2_ptr) + r18_z, r18_value)
  }

def stageOriginal19 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_3_ptr : RegionName := "vto_copy_3"
  let vmul_16_ptr : RegionName := "vmul_16"
  triton {
    r19_z = tl.arange($(262144))
    r19_value = (tl.load($(input0_ptr) + ((((r19_z / $(131072)) % $(2)) * $(262144)) + (((r19_z / $(8192)) % $(16)) * $(16384)) + (((r19_z / $(64)) % $(128)) * $(128)) + (r19_z % $(64))), dtype=tl.bfloat16) * tl.load($(vto_copy_3_ptr) + ((((r19_z / $(64)) % $(128)) * $(128)) + (r19_z % $(64))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(262144)])
    tl.store($(vmul_16_ptr) + r19_z, r19_value)
  }

def stageOriginal20 : ComputeKernel :=
  let vmul_13_ptr : RegionName := "vmul_13"
  let vmul_16_ptr : RegionName := "vmul_16"
  let vadd_3_ptr : RegionName := "vadd_3"
  triton {
    r20_z = tl.arange($(262144))
    r20_value = (tl.load($(vmul_13_ptr) + ((((r20_z / $(131072)) % $(2)) * $(131072)) + (((r20_z / $(8192)) % $(16)) * $(8192)) + (((r20_z / $(64)) % $(128)) * $(64)) + (r20_z % $(64))), dtype=tl.bfloat16) + tl.load($(vmul_16_ptr) + ((((r20_z / $(131072)) % $(2)) * $(131072)) + (((r20_z / $(8192)) % $(16)) * $(8192)) + (((r20_z / $(64)) % $(128)) * $(64)) + (r20_z % $(64))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(262144)])
    tl.store($(vadd_3_ptr) + r20_z, r20_value)
  }

def stageOriginal21 : ComputeKernel :=
  let vadd_2_ptr : RegionName := "vadd_2"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r21_z = tl.arange($(524288))
    r21_value = tl.where((((r21_z % $(128)) >= $(1)) & ((r21_z % $(128)) < $(128)) & (((r21_z % $(128)) - $(1)) % $(2) == $(0))), tl.load($(vadd_2_ptr) + ((((r21_z / $(262144)) % $(2)) * $(131072)) + (((r21_z / $(16384)) % $(16)) * $(8192)) + (((r21_z / $(128)) % $(128)) * $(64)) + ((((r21_z % $(128)) - $(1)) / $(2)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(524288)])
    tl.store($(vslice_backward_ptr) + r21_z, r21_value)
  }

def stageOriginal22 : ComputeKernel :=
  let vadd_3_ptr : RegionName := "vadd_3"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r22_z = tl.arange($(524288))
    r22_value = tl.where((((r22_z % $(128)) >= $(0)) & ((r22_z % $(128)) < $(128)) & (((r22_z % $(128)) - $(0)) % $(2) == $(0))), tl.load($(vadd_3_ptr) + ((((r22_z / $(262144)) % $(2)) * $(131072)) + (((r22_z / $(16384)) % $(16)) * $(8192)) + (((r22_z / $(128)) % $(128)) * $(64)) + ((((r22_z % $(128)) - $(0)) / $(2)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(524288)])
    tl.store($(vslice_backward_1_ptr) + r22_z, r22_value)
  }

def stageOriginal23 : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    r23_z = tl.arange($(524288))
    r23_value = (tl.load($(vslice_backward_ptr) + ((((r23_z / $(262144)) % $(2)) * $(262144)) + (((r23_z / $(16384)) % $(16)) * $(16384)) + (((r23_z / $(128)) % $(128)) * $(128)) + (r23_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_1_ptr) + ((((r23_z / $(262144)) % $(2)) * $(262144)) + (((r23_z / $(16384)) % $(16)) * $(16384)) + (((r23_z / $(128)) % $(128)) * $(128)) + (r23_z % $(128))), dtype=tl.bfloat16))
    r23_value = r23_value.to(tl.bfloat16)
    r23_value = tl.broadcast_to(r23_value, [$(524288)])
    tl.store($(vadd_4_ptr) + r23_z, r23_value)
  }

def stageOriginal24 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_4_ptr : RegionName := "vadd_4"
  triton {
    z = tl.arange($(524288))
    value = tl.load($(vadd_4_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(16384)) % $(16)) * $(16384)) + (((z / $(128)) % $(128)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_source : VeriTile.Bench.PretrainKernels.local_rope_interleave_dx.Kernels.original.surfaceBody =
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
  stageOriginal23.surfaceBody ++
  stageOriginal24.surfaceBody := rfl

#axiomsClean original_source

def stageCandidate0 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(64))
    r0_value = tl.toReal((tl.cast(r0_z, tl.int64) * tl.full([], $(2), dtype=tl.int64)))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(64)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

def stageCandidate1 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r1_z = tl.arange($(64))
    r1_value = (tl.load($(candidate_vto_copy_ptr) + r1_z, dtype=tl.float32) / 128.0)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(64)])
    tl.store($(candidate_vdiv_ptr) + r1_z, r1_value)
  }

def stageCandidate2 : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  triton {
    r2_z = tl.arange($(64))
    r2_value = tl.extra.cuda.libdevice.pow($(10000), tl.load($(candidate_vdiv_ptr) + r2_z, dtype=tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(64)])
    tl.store($(candidate_vpow_1_ptr) + r2_z, r2_value)
  }

def stageCandidate3 : ComputeKernel :=
  let candidate_vpow_1_ptr : RegionName := "candidate_vpow_1"
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  triton {
    r3_z = tl.arange($(64))
    r3_value = 1.0 / tl.load($(candidate_vpow_1_ptr) + r3_z, dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(64)])
    tl.store($(candidate_vreciprocal_ptr) + r3_z, r3_value)
  }

def stageCandidate4 : ComputeKernel :=
  let candidate_vreciprocal_ptr : RegionName := "candidate_vreciprocal"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r4_z = tl.arange($(64))
    r4_value = (tl.load($(candidate_vreciprocal_ptr) + r4_z, dtype=tl.float32) * 1.0)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(64)])
    tl.store($(candidate_vmul_ptr) + r4_z, r4_value)
  }

def stageCandidate5 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r5_z = tl.arange($(8192))
    r5_value = (((r5_z / $(64)) % $(128)) * tl.load($(candidate_vmul_ptr) + (r5_z % $(64)), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(8192)])
    tl.store($(candidate_vmul_1_ptr) + r5_z, r5_value)
  }

def stageCandidate6 : ComputeKernel :=
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  triton {
    r6_z = tl.arange($(128))
    r6_value = tl.where(r6_z < $(64), (tl.cast((r6_z - $(0)), tl.int64) * tl.full([], $(2), dtype=tl.int64)), (tl.full([], $(1), dtype=tl.int64) + (tl.cast((r6_z - $(64)), tl.int64) * tl.full([], $(2), dtype=tl.int64))))
    r6_value = tl.broadcast_to(r6_value, [$(128)])
    tl.store($(candidate_vcat_ptr) + r6_z, r6_value)
  }

def stageCandidate7 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vcos_ptr : RegionName := "candidate_vcos"
  triton {
    r7_z = tl.arange($(16384))
    r7_value = tl.cos(tl.load($(candidate_vmul_1_ptr) + ((((r7_z / $(128)) % $(128)) * $(64)) + ((((((r7_z / $(128)) % $(128)) * $(128)) + (r7_z % $(128))) / $(2)) % $(64))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(16384)])
    tl.store($(candidate_vcos_ptr) + r7_z, r7_value)
  }

def stageCandidate8 : ComputeKernel :=
  let candidate_vcos_ptr : RegionName := "candidate_vcos"
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  triton {
    r8_z = tl.arange($(16384))
    r8_value = (tl.load($(candidate_vcos_ptr) + ((((r8_z / $(128)) % $(128)) * $(128)) + (r8_z % $(128))), dtype=tl.float32) * 1.0)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(16384)])
    tl.store($(candidate_vmul_3_ptr) + r8_z, r8_value)
  }

def stageCandidate9 : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  triton {
    r9_z = tl.arange($(16384))
    r9_value = tl.sin(tl.load($(candidate_vmul_1_ptr) + ((((r9_z / $(128)) % $(128)) * $(64)) + ((((((r9_z / $(128)) % $(128)) * $(128)) + (r9_z % $(128))) / $(2)) % $(64))), dtype=tl.float32))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(16384)])
    tl.store($(candidate_vsin_ptr) + r9_z, r9_value)
  }

def stageCandidate10 : ComputeKernel :=
  let candidate_vsin_ptr : RegionName := "candidate_vsin"
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  triton {
    r10_z = tl.arange($(16384))
    r10_value = (tl.load($(candidate_vsin_ptr) + ((((r10_z / $(128)) % $(128)) * $(128)) + (r10_z % $(128))), dtype=tl.float32) * 1.0)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(16384)])
    tl.store($(candidate_vmul_4_ptr) + r10_z, r10_value)
  }

def stageCandidate11 : ComputeKernel :=
  let candidate_vmul_3_ptr : RegionName := "candidate_vmul_3"
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  triton {
    r11_z = tl.arange($(16384))
    r11_value = tl.load($(candidate_vmul_3_ptr) + ((((r11_z / $(128)) % $(128)) * $(128)) + (r11_z % $(128))), dtype=tl.float32)
    r11_value = r11_value.to(tl.bfloat16)
    r11_value = tl.broadcast_to(r11_value, [$(16384)])
    tl.store($(candidate_vto_copy_2_ptr) + r11_z, r11_value)
  }

def stageCandidate12 : ComputeKernel :=
  let candidate_vmul_4_ptr : RegionName := "candidate_vmul_4"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r12_z = tl.arange($(16384))
    r12_value = tl.load($(candidate_vmul_4_ptr) + ((((r12_z / $(128)) % $(128)) * $(128)) + (r12_z % $(128))), dtype=tl.float32)
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(16384)])
    tl.store($(candidate_vto_copy_3_ptr) + r12_z, r12_value)
  }

def stageCandidate13 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vcat_ptr : RegionName := "candidate_vcat"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  triton {
    r13_z = tl.arange($(524288))
    r13_value = tl.cast(0.0, tl.bfloat16)
    for r13_lane in range($(128)) {
      r13_value = tl.where(tl.load($(candidate_vcat_ptr) + (r13_lane % $(128)), dtype=tl.int64) == (r13_z % $(128)), r13_value + tl.load($(input0_ptr) + ((((r13_z / $(262144)) % $(2)) * $(262144)) + (((r13_z / $(16384)) % $(16)) * $(16384)) + (((r13_z / $(128)) % $(128)) * $(128)) + (r13_lane % $(128))), dtype=tl.bfloat16), r13_value)
    }
    r13_value = r13_value.to(tl.bfloat16)
    r13_value = tl.broadcast_to(r13_value, [$(524288)])
    tl.store($(candidate_vindex_put_ptr) + r13_z, r13_value)
  }

def blockCandidate130 := (stageCandidate13.surfaceBody.drop 0).take 2
def loopCandidate130 : List ComputeStmt :=
  match (stageCandidate13.surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def blockCandidate131 := (stageCandidate13.surfaceBody.drop 3).take 3
theorem piecesCandidate13 : stageCandidate13.surfaceBody = blockCandidate130 ++ [.forRangeDyn "r13_lane" (.constNat 0) (.constNat 128) (.constNat 1) loopCandidate130] ++ blockCandidate131 := rfl

def stageCandidate14 : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r14_z = tl.arange($(524288))
    r14_value = (tl.load($(candidate_vindex_put_ptr) + ((((r14_z / $(2048)) % $(2)) * $(262144)) + (((r14_z / $(128)) % $(16)) * $(16384)) + (((r14_z / $(4096)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_3_ptr) + ((((r14_z / $(4096)) % $(128)) * $(128)) + (r14_z % $(128))), dtype=tl.bfloat16))
    r14_value = r14_value.to(tl.bfloat16)
    r14_value = tl.broadcast_to(r14_value, [$(524288)])
    tl.store($(candidate_vmul_7_ptr) + r14_z, r14_value)
  }

def stageCandidate15 : ComputeKernel :=
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  triton {
    r15_z = tl.arange($(262144))
    r15_value = -tl.load($(candidate_vmul_7_ptr) + ((((r15_z / $(2048)) % $(128)) * $(4096)) + (((r15_z / $(1024)) % $(2)) * $(2048)) + (((r15_z / $(64)) % $(16)) * $(128)) + ((r15_z % $(64)) * $(2))), dtype=tl.bfloat16)
    r15_value = r15_value.to(tl.bfloat16)
    r15_value = tl.broadcast_to(r15_value, [$(262144)])
    tl.store($(candidate_vneg_1_ptr) + r15_z, r15_value)
  }

def stageCandidate16 : ComputeKernel :=
  let candidate_vneg_1_ptr : RegionName := "candidate_vneg_1"
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  triton {
    r16_z = tl.arange($(524288))
    r16_value = tl.where((((r16_z % $(128)) >= $(1)) & ((r16_z % $(128)) < $(128)) & (((r16_z % $(128)) - $(1)) % $(2) == $(0))), tl.load($(candidate_vneg_1_ptr) + ((((r16_z / $(4096)) % $(128)) * $(2048)) + (((r16_z / $(2048)) % $(2)) * $(1024)) + (((r16_z / $(128)) % $(16)) * $(64)) + ((((r16_z % $(128)) - $(1)) / $(2)) % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r16_value = r16_value.to(tl.bfloat16)
    r16_value = tl.broadcast_to(r16_value, [$(524288)])
    tl.store($(candidate_vslice_backward_ptr) + r16_z, r16_value)
  }

def stageCandidate17 : ComputeKernel :=
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  triton {
    r17_z = tl.arange($(524288))
    r17_value = tl.where((((r17_z % $(128)) >= $(0)) & ((r17_z % $(128)) < $(128)) & (((r17_z % $(128)) - $(0)) % $(2) == $(0))), tl.load($(candidate_vmul_7_ptr) + ((((((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + ((((r17_z % $(128)) - $(0)) / $(2)) * $(2)) + $(1)) / $(4096)) % $(128)) * $(4096)) + (((((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + ((((r17_z % $(128)) - $(0)) / $(2)) * $(2)) + $(1)) / $(2048)) % $(2)) * $(2048)) + (((((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + ((((r17_z % $(128)) - $(0)) / $(2)) * $(2)) + $(1)) / $(128)) % $(16)) * $(128)) + (((((r17_z / $(4096)) % $(128)) * $(4096)) + (((r17_z / $(2048)) % $(2)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + ((((r17_z % $(128)) - $(0)) / $(2)) * $(2)) + $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r17_value = r17_value.to(tl.bfloat16)
    r17_value = tl.broadcast_to(r17_value, [$(524288)])
    tl.store($(candidate_vslice_backward_1_ptr) + r17_z, r17_value)
  }

def stageCandidate18 : ComputeKernel :=
  let candidate_vslice_backward_ptr : RegionName := "candidate_vslice_backward"
  let candidate_vslice_backward_1_ptr : RegionName := "candidate_vslice_backward_1"
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  triton {
    r18_z = tl.arange($(524288))
    r18_value = (tl.load($(candidate_vslice_backward_ptr) + ((((r18_z / $(4096)) % $(128)) * $(4096)) + (((r18_z / $(2048)) % $(2)) * $(2048)) + (((r18_z / $(128)) % $(16)) * $(128)) + (r18_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vslice_backward_1_ptr) + ((((r18_z / $(4096)) % $(128)) * $(4096)) + (((r18_z / $(2048)) % $(2)) * $(2048)) + (((r18_z / $(128)) % $(16)) * $(128)) + (r18_z % $(128))), dtype=tl.bfloat16))
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(524288)])
    tl.store($(candidate_vadd_1_ptr) + r18_z, r18_value)
  }

def stageCandidate19 : ComputeKernel :=
  let candidate_vto_copy_2_ptr : RegionName := "candidate_vto_copy_2"
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r19_z = tl.arange($(524288))
    r19_value = (tl.load($(candidate_vindex_put_ptr) + ((((r19_z / $(2048)) % $(2)) * $(262144)) + (((r19_z / $(128)) % $(16)) * $(16384)) + (((r19_z / $(4096)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_2_ptr) + ((((r19_z / $(4096)) % $(128)) * $(128)) + (r19_z % $(128))), dtype=tl.bfloat16))
    r19_value = r19_value.to(tl.bfloat16)
    r19_value = tl.broadcast_to(r19_value, [$(524288)])
    tl.store($(candidate_vmul_8_ptr) + r19_z, r19_value)
  }

def stageCandidate20 : ComputeKernel :=
  let candidate_vadd_1_ptr : RegionName := "candidate_vadd_1"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  triton {
    r20_z = tl.arange($(524288))
    r20_value = (tl.load($(candidate_vadd_1_ptr) + ((((r20_z / $(4096)) % $(128)) * $(4096)) + (((r20_z / $(2048)) % $(2)) * $(2048)) + (((r20_z / $(128)) % $(16)) * $(128)) + (r20_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vmul_8_ptr) + ((((r20_z / $(4096)) % $(128)) * $(4096)) + (((r20_z / $(2048)) % $(2)) * $(2048)) + (((r20_z / $(128)) % $(16)) * $(128)) + (r20_z % $(128))), dtype=tl.bfloat16))
    r20_value = r20_value.to(tl.bfloat16)
    r20_value = tl.broadcast_to(r20_value, [$(524288)])
    tl.store($(candidate_vadd_2_ptr) + r20_z, r20_value)
  }

def stageCandidate21 : ComputeKernel :=
  let candidate_vindex_put_ptr : RegionName := "candidate_vindex_put"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  triton {
    r21_z = tl.arange($(524288))
    r21_value = tl.where((((r21_z % $(128)) >= $(128)) & ((r21_z % $(128)) < $(128)) & (((r21_z % $(128)) - $(128)) % $(1) == $(0))), tl.load($(candidate_vindex_put_ptr) + ((((r21_z / $(2048)) % $(2)) * $(262144)) + (((r21_z / $(128)) % $(16)) * $(16384)) + (((r21_z / $(4096)) % $(128)) * $(128)) + ((((r21_z % $(128)) - $(128)) + $(128)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r21_value = r21_value.to(tl.bfloat16)
    r21_value = tl.broadcast_to(r21_value, [$(524288)])
    tl.store($(candidate_vslice_backward_2_ptr) + r21_z, r21_value)
  }

def stageCandidate22 : ComputeKernel :=
  let candidate_vadd_2_ptr : RegionName := "candidate_vadd_2"
  let candidate_vslice_backward_2_ptr : RegionName := "candidate_vslice_backward_2"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    r22_z = tl.arange($(524288))
    r22_value = (tl.load($(candidate_vslice_backward_2_ptr) + ((((r22_z / $(4096)) % $(128)) * $(4096)) + (((r22_z / $(2048)) % $(2)) * $(2048)) + (((r22_z / $(128)) % $(16)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16) + tl.load($(candidate_vadd_2_ptr) + ((((r22_z / $(4096)) % $(128)) * $(4096)) + (((r22_z / $(2048)) % $(2)) * $(2048)) + (((r22_z / $(128)) % $(16)) * $(128)) + (r22_z % $(128))), dtype=tl.bfloat16))
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(524288)])
    tl.store($(candidate_vadd_3_ptr) + r22_z, r22_value)
  }

def stageCandidate23 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vadd_3_ptr : RegionName := "candidate_vadd_3"
  triton {
    z = tl.arange($(524288))
    value = tl.load($(candidate_vadd_3_ptr) + ((((z / $(128)) % $(128)) * $(4096)) + (((z / $(262144)) % $(2)) * $(2048)) + (((z / $(16384)) % $(16)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_rope_interleave_dx.Kernels.candidate.surfaceBody =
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
  stageCandidate23.surfaceBody := rfl

#axiomsClean candidate_source

end
end VeriTile.Triton.FP.RopeInterleaveDXPair
