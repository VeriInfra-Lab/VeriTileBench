import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Kernels

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def originalStage0 (span : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let vge_ptr : RegionName := "vge"
  triton {
    r0_z = tl.arange($(span))
    r0_value = (tl.load($(parameter1_ptr) + ((((r0_z / $(2)) % $(128)) * $(2)) + (r0_z % $(2))), dtype=tl.float32) >= 0.125)
    r0_value = tl.broadcast_to(r0_value, [$(span)])
    tl.store($(vge_ptr) + r0_z, r0_value)
  }

def originalStage1 (span : Nat) : ComputeKernel :=
  let vge_ptr : RegionName := "vge"
  let parameter0_ptr : RegionName := "parameter0"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r1_z = tl.arange($(span))
    r1_value = tl.where(tl.load($(vge_ptr) + ((((r1_z / $(2)) % $(128)) * $(2)) + (r1_z % $(2))), dtype=tl.int1), tl.load($(parameter0_ptr) + ((((r1_z / $(2)) % $(128)) * $(2)) + (r1_z % $(2))), dtype=tl.int64), (-tl.full([], $(100), dtype=tl.int64)))
    r1_value = tl.broadcast_to(r1_value, [$(span)])
    tl.store($(vwhere_ptr) + r1_z, r1_value)
  }

def originalStage2 (span : Nat) : ComputeKernel :=
  let vge_ptr : RegionName := "vge"
  let vwhere_ptr : RegionName := "vwhere"
  let vwhere_1_ptr : RegionName := "vwhere_1"
  triton {
    r2_z = tl.arange($(span))
    r2_value = tl.where(tl.load($(vge_ptr) + ((((r2_z / $(2)) % $(128)) * $(2)) + (r2_z % $(2))), dtype=tl.int1), tl.load($(vwhere_ptr) + ((((r2_z / $(2)) % $(128)) * $(2)) + (r2_z % $(2))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r2_value = tl.broadcast_to(r2_value, [$(span)])
    tl.store($(vwhere_1_ptr) + r2_z, r2_value)
  }

def originalStage3 (span : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r3_z = tl.arange($(span))
    r3_value = tl.load($(input0_ptr) + ((((r3_z / $(2048)) % $(128)) * $(2048)) + (((r3_z / $(1024)) % $(2)) * $(1024)) + (r3_z % $(1024))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(span)])
    tl.store($(vto_copy_ptr) + r3_z, r3_value)
  }

def originalStage4 (span : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmax_1_value_ptr : RegionName := "vmax_1_value"
  triton {
    r4_z = tl.arange($(span))
    r4_lane = tl.arange($(1024))
    r4_row_values = tl.load($(vto_copy_ptr) + ((((r4_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r4_z[:, None] % $(2)) * $(1024)) + (r4_lane[None, :] % $(1024))), dtype=tl.float32)
    r4_value = tl.max(r4_row_values, axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(span)])
    tl.store($(vmax_1_value_ptr) + r4_z, r4_value)
  }

def originalStage5 (span : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmax_1_index_ptr : RegionName := "vmax_1_index"
  triton {
    r5_z = tl.arange($(span))
    r5_lane = tl.arange($(1024))
    r5_row_values = tl.load($(vto_copy_ptr) + ((((r5_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r5_z[:, None] % $(2)) * $(1024)) + (r5_lane[None, :] % $(1024))), dtype=tl.float32)
    r5_value = tl.argmax(r5_row_values, axis=1)
    r5_value = tl.cast(r5_value, tl.int64)
    r5_value = tl.broadcast_to(r5_value, [$(span)])
    tl.store($(vmax_1_index_ptr) + r5_z, r5_value)
  }

def originalStage6 (span : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmax_1_value_ptr : RegionName := "vmax_1_value"
  let vsub_ptr : RegionName := "vsub"
  triton {
    r6_z = tl.arange($(span))
    r6_value = (tl.load($(vto_copy_ptr) + ((((r6_z / $(2048)) % $(128)) * $(2048)) + (((r6_z / $(1024)) % $(2)) * $(1024)) + (r6_z % $(1024))), dtype=tl.float32) - tl.load($(vmax_1_value_ptr) + ((((r6_z / $(2048)) % $(128)) * $(2)) + ((r6_z / $(1024)) % $(2))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(span)])
    tl.store($(vsub_ptr) + r6_z, r6_value)
  }

def originalStage7 (span : Nat) : ComputeKernel :=
  let vsub_ptr : RegionName := "vsub"
  let vexp_ptr : RegionName := "vexp"
  triton {
    r7_z = tl.arange($(span))
    r7_value = tl.exp(tl.load($(vsub_ptr) + ((((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(1024)) % $(2)) * $(1024)) + (r7_z % $(1024))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(span)])
    tl.store($(vexp_ptr) + r7_z, r7_value)
  }

def originalStage8 (span : Nat) : ComputeKernel :=
  let vexp_ptr : RegionName := "vexp"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r8_z = tl.arange($(span))
    r8_lane = tl.arange($(1024))
    r8_value = tl.sum(tl.load($(vexp_ptr) + ((((r8_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r8_z[:, None] % $(2)) * $(1024)) + r8_lane[None, :]), dtype=tl.float32), axis=1)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(span)])
    tl.store($(vsum_1_ptr) + r8_z, r8_value)
  }

def originalStage9 (span : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vlog_ptr : RegionName := "vlog"
  triton {
    r9_z = tl.arange($(span))
    r9_value = tl.log(tl.load($(vsum_1_ptr) + ((((r9_z / $(2)) % $(128)) * $(2)) + (r9_z % $(2))), dtype=tl.float32))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(span)])
    tl.store($(vlog_ptr) + r9_z, r9_value)
  }

def originalStage10 (span : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vwhere_1_ptr : RegionName := "vwhere_1"
  let vgather_ptr : RegionName := "vgather"
  triton {
    r10_z = tl.arange($(span))
    r10_value = tl.load($(vto_copy_ptr) + (((((r10_z / $(2)) % $(128)) * $(2048)) + ((r10_z % $(2)) * $(1024))) + (tl.load($(vwhere_1_ptr) + ((((r10_z / $(2)) % $(128)) * $(2)) + (r10_z % $(2))), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(span)])
    tl.store($(vgather_ptr) + r10_z, r10_value)
  }

def originalStage11 (span : Nat) : ComputeKernel :=
  let vgather_ptr : RegionName := "vgather"
  let vmax_1_value_ptr : RegionName := "vmax_1_value"
  let vsub_1_ptr : RegionName := "vsub_1"
  triton {
    r11_z = tl.arange($(span))
    r11_value = (tl.load($(vgather_ptr) + ((((r11_z / $(2)) % $(128)) * $(2)) + (r11_z % $(2))), dtype=tl.float32) - tl.load($(vmax_1_value_ptr) + ((((r11_z / $(2)) % $(128)) * $(2)) + (r11_z % $(2))), dtype=tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(span)])
    tl.store($(vsub_1_ptr) + r11_z, r11_value)
  }

def originalStage12 (span : Nat) : ComputeKernel :=
  let vsub_1_ptr : RegionName := "vsub_1"
  let vlog_ptr : RegionName := "vlog"
  let vsub_2_ptr : RegionName := "vsub_2"
  triton {
    r12_z = tl.arange($(span))
    r12_value = (tl.load($(vsub_1_ptr) + ((((r12_z / $(2)) % $(128)) * $(2)) + (r12_z % $(2))), dtype=tl.float32) - tl.load($(vlog_ptr) + ((((r12_z / $(2)) % $(128)) * $(2)) + (r12_z % $(2))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(span)])
    tl.store($(vsub_2_ptr) + r12_z, r12_value)
  }

def originalStage13 (span : Nat) : ComputeKernel :=
  let vsub_2_ptr : RegionName := "vsub_2"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r13_z = tl.arange($(span))
    r13_value = -tl.load($(vsub_2_ptr) + ((((r13_z / $(2)) % $(128)) * $(2)) + (r13_z % $(2))), dtype=tl.float32)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(span)])
    tl.store($(vneg_ptr) + r13_z, r13_value)
  }

def originalStage14 (span : Nat) : ComputeKernel :=
  let vge_ptr : RegionName := "vge"
  let vneg_ptr : RegionName := "vneg"
  let vwhere_2_ptr : RegionName := "vwhere_2"
  triton {
    r14_z = tl.arange($(span))
    r14_value = tl.where(tl.load($(vge_ptr) + ((((r14_z / $(2)) % $(128)) * $(2)) + (r14_z % $(2))), dtype=tl.int1), tl.load($(vneg_ptr) + ((((r14_z / $(2)) % $(128)) * $(2)) + (r14_z % $(2))), dtype=tl.float32), 0.0)
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(span)])
    tl.store($(vwhere_2_ptr) + r14_z, r14_value)
  }

def originalStage15 (span : Nat) : ComputeKernel :=
  let vwhere_2_ptr : RegionName := "vwhere_2"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(span))
    value = tl.load($(vwhere_2_ptr) + ((((z / $(2)) % $(128)) * $(2)) + (z % $(2))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(span)])
    tl.store($(out_ptr) + z, value)
  }

theorem original_stages : VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.original.surfaceBody = (originalStage0 256).surfaceBody ++ (originalStage1 256).surfaceBody ++ (originalStage2 256).surfaceBody ++ (originalStage3 262144).surfaceBody ++ (originalStage4 256).surfaceBody ++ (originalStage5 256).surfaceBody ++ (originalStage6 262144).surfaceBody ++ (originalStage7 262144).surfaceBody ++ (originalStage8 256).surfaceBody ++ (originalStage9 256).surfaceBody ++ (originalStage10 256).surfaceBody ++ (originalStage11 256).surfaceBody ++ (originalStage12 256).surfaceBody ++ (originalStage13 256).surfaceBody ++ (originalStage14 256).surfaceBody ++ (originalStage15 256).surfaceBody := by rfl

def candidateStage0 (span : Nat) : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r0_z = tl.arange($(span))
    r0_value = (tl.load($(parameter1_ptr) + ((((r0_z / $(2)) % $(128)) * $(2)) + (r0_z % $(2))), dtype=tl.float32) >= 0.125)
    r0_value = tl.broadcast_to(r0_value, [$(span)])
    tl.store($(candidate_vge_ptr) + r0_z, r0_value)
  }

def candidateStage1 (span : Nat) : ComputeKernel :=
  let candidate_vge_ptr : RegionName := "candidate_vge"
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r1_z = tl.arange($(span))
    r1_value = tl.where(tl.load($(candidate_vge_ptr) + ((((r1_z / $(2)) % $(128)) * $(2)) + (r1_z % $(2))), dtype=tl.int1), tl.load($(parameter0_ptr) + ((((r1_z / $(2)) % $(128)) * $(2)) + (r1_z % $(2))), dtype=tl.int64), (-tl.full([], $(100), dtype=tl.int64)))
    r1_value = tl.broadcast_to(r1_value, [$(span)])
    tl.store($(candidate_vwhere_ptr) + r1_z, r1_value)
  }

def candidateStage2 (span : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r2_z = tl.arange($(span))
    r2_value = tl.load($(input0_ptr) + ((((r2_z / $(2048)) % $(128)) * $(2048)) + (((r2_z / $(1024)) % $(2)) * $(1024)) + (r2_z % $(1024))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(span)])
    tl.store($(candidate_vto_copy_ptr) + r2_z, r2_value)
  }

def candidateStage3 (span : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vne_ptr : RegionName := "candidate_vne"
  triton {
    r3_z = tl.arange($(span))
    r3_value = (tl.load($(candidate_vwhere_ptr) + ((((r3_z / $(2)) % $(128)) * $(2)) + (r3_z % $(2))), dtype=tl.int64) != (-tl.full([], $(100), dtype=tl.int64)))
    r3_value = tl.broadcast_to(r3_value, [$(span)])
    tl.store($(candidate_vne_ptr) + r3_z, r3_value)
  }

def candidateStage4 (span : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmax_1_value_ptr : RegionName := "candidate_vmax_1_value"
  triton {
    r4_z = tl.arange($(span))
    r4_lane = tl.arange($(1024))
    r4_row_values = tl.load($(candidate_vto_copy_ptr) + ((((r4_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r4_z[:, None] % $(2)) * $(1024)) + (r4_lane[None, :] % $(1024))), dtype=tl.float32)
    r4_value = tl.max(r4_row_values, axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(span)])
    tl.store($(candidate_vmax_1_value_ptr) + r4_z, r4_value)
  }

def candidateStage5 (span : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmax_1_index_ptr : RegionName := "candidate_vmax_1_index"
  triton {
    r5_z = tl.arange($(span))
    r5_lane = tl.arange($(1024))
    r5_row_values = tl.load($(candidate_vto_copy_ptr) + ((((r5_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r5_z[:, None] % $(2)) * $(1024)) + (r5_lane[None, :] % $(1024))), dtype=tl.float32)
    r5_value = tl.argmax(r5_row_values, axis=1)
    r5_value = tl.cast(r5_value, tl.int64)
    r5_value = tl.broadcast_to(r5_value, [$(span)])
    tl.store($(candidate_vmax_1_index_ptr) + r5_z, r5_value)
  }

def candidateStage6 (span : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmax_1_value_ptr : RegionName := "candidate_vmax_1_value"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r6_z = tl.arange($(span))
    r6_value = (tl.load($(candidate_vto_copy_ptr) + ((((r6_z / $(2048)) % $(128)) * $(2048)) + (((r6_z / $(1024)) % $(2)) * $(1024)) + (r6_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_1_value_ptr) + ((((r6_z / $(2048)) % $(128)) * $(2)) + ((r6_z / $(1024)) % $(2))), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(span)])
    tl.store($(candidate_vsub_ptr) + r6_z, r6_value)
  }

def candidateStage7 (span : Nat) : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vexp_ptr : RegionName := "candidate_vexp"
  triton {
    r7_z = tl.arange($(span))
    r7_value = tl.exp(tl.load($(candidate_vsub_ptr) + ((((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(1024)) % $(2)) * $(1024)) + (r7_z % $(1024))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(span)])
    tl.store($(candidate_vexp_ptr) + r7_z, r7_value)
  }

def candidateStage8 (span : Nat) : ComputeKernel :=
  let candidate_vexp_ptr : RegionName := "candidate_vexp"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r8_z = tl.arange($(span))
    r8_lane = tl.arange($(1024))
    r8_value = tl.sum(tl.load($(candidate_vexp_ptr) + ((((r8_z[:, None] / $(2)) % $(128)) * $(2048)) + ((r8_z[:, None] % $(2)) * $(1024)) + r8_lane[None, :]), dtype=tl.float32), axis=1)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(span)])
    tl.store($(candidate_vsum_1_ptr) + r8_z, r8_value)
  }

def candidateStage9 (span : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r9_z = tl.arange($(span))
    r9_value = tl.maximum(tl.load($(candidate_vwhere_ptr) + ((((r9_z / $(2)) % $(128)) * $(2)) + (r9_z % $(2))), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(span)])
    tl.store($(candidate_vclamp_min_ptr) + r9_z, r9_value)
  }

def candidateStage10 (span : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  triton {
    r10_z = tl.arange($(span))
    r10_value = tl.load($(candidate_vto_copy_ptr) + (((((r10_z / $(2)) % $(128)) * $(2048)) + ((r10_z % $(2)) * $(1024))) + (tl.load($(candidate_vclamp_min_ptr) + ((((r10_z / $(2)) % $(128)) * $(2)) + (r10_z % $(2))), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(span)])
    tl.store($(candidate_vgather_ptr) + r10_z, r10_value)
  }

def candidateStage11 (span : Nat) : ComputeKernel :=
  let candidate_vgather_ptr : RegionName := "candidate_vgather"
  let candidate_vmax_1_value_ptr : RegionName := "candidate_vmax_1_value"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r11_z = tl.arange($(span))
    r11_value = (tl.load($(candidate_vgather_ptr) + ((((r11_z / $(2)) % $(128)) * $(2)) + (r11_z % $(2))), dtype=tl.float32) - tl.load($(candidate_vmax_1_value_ptr) + ((((r11_z / $(2)) % $(128)) * $(2)) + (r11_z % $(2))), dtype=tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(span)])
    tl.store($(candidate_vsub_1_ptr) + r11_z, r11_value)
  }

def candidateStage12 (span : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vlog_ptr : RegionName := "candidate_vlog"
  triton {
    r12_z = tl.arange($(span))
    r12_value = tl.log(tl.load($(candidate_vsum_1_ptr) + ((((r12_z / $(2)) % $(128)) * $(2)) + (r12_z % $(2))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(span)])
    tl.store($(candidate_vlog_ptr) + r12_z, r12_value)
  }

def candidateStage13 (span : Nat) : ComputeKernel :=
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vlog_ptr : RegionName := "candidate_vlog"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  triton {
    r13_z = tl.arange($(span))
    r13_value = (tl.load($(candidate_vsub_1_ptr) + ((((r13_z / $(2)) % $(128)) * $(2)) + (r13_z % $(2))), dtype=tl.float32) - tl.load($(candidate_vlog_ptr) + ((((r13_z / $(2)) % $(128)) * $(2)) + (r13_z % $(2))), dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(span)])
    tl.store($(candidate_vsub_2_ptr) + r13_z, r13_value)
  }

def candidateStage14 (span : Nat) : ComputeKernel :=
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r14_z = tl.arange($(span))
    r14_value = -tl.load($(candidate_vsub_2_ptr) + ((((r14_z / $(2)) % $(128)) * $(2)) + (r14_z % $(2))), dtype=tl.float32)
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(span)])
    tl.store($(candidate_vneg_ptr) + r14_z, r14_value)
  }

def candidateStage15 (span : Nat) : ComputeKernel :=
  let candidate_vne_ptr : RegionName := "candidate_vne"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  triton {
    r15_z = tl.arange($(span))
    r15_value = tl.where(tl.load($(candidate_vne_ptr) + ((((r15_z / $(2)) % $(128)) * $(2)) + (r15_z % $(2))), dtype=tl.int1), tl.load($(candidate_vneg_ptr) + ((((r15_z / $(2)) % $(128)) * $(2)) + (r15_z % $(2))), dtype=tl.float32), 0.0)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(span)])
    tl.store($(candidate_vwhere_2_ptr) + r15_z, r15_value)
  }

def candidateStage16 (span : Nat) : ComputeKernel :=
  let candidate_vwhere_2_ptr : RegionName := "candidate_vwhere_2"
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(span))
    value = tl.load($(candidate_vwhere_2_ptr) + ((((z / $(2)) % $(128)) * $(2)) + (z % $(2))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(span)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_stages : VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.candidate.surfaceBody = (candidateStage0 256).surfaceBody ++ (candidateStage1 256).surfaceBody ++ (candidateStage2 262144).surfaceBody ++ (candidateStage3 256).surfaceBody ++ (candidateStage4 256).surfaceBody ++ (candidateStage5 256).surfaceBody ++ (candidateStage6 262144).surfaceBody ++ (candidateStage7 262144).surfaceBody ++ (candidateStage8 256).surfaceBody ++ (candidateStage9 256).surfaceBody ++ (candidateStage10 256).surfaceBody ++ (candidateStage11 256).surfaceBody ++ (candidateStage12 256).surfaceBody ++ (candidateStage13 256).surfaceBody ++ (candidateStage14 256).surfaceBody ++ (candidateStage15 256).surfaceBody ++ (candidateStage16 256).surfaceBody := by rfl

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
