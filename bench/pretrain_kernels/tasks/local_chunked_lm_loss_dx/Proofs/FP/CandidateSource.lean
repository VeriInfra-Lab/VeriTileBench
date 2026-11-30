import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Kernels
import VeriTile.Meta.StatementAudit

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

def candidate0 : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(65536))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(64)) % $(1024)) * $(64)) + (r0_z % $(64))), dtype=tl.bfloat16) * tl.cast(0.05, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(65536)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate1 : ComputeKernel :=
  let parameter2_ptr : RegionName := "parameter2"
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  triton {
    r1_z = tl.arange($(320))
    r1_value = (tl.load($(parameter2_ptr) + r1_z, dtype=tl.float32) > 0.3)
    r1_value = tl.broadcast_to(r1_value, [$(320)])
    tl.store($(candidate_vgt_ptr) + r1_z, r1_value)
  }

def candidate2 : ComputeKernel :=
  let candidate_vgt_ptr : RegionName := "candidate_vgt"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r2_z = tl.arange($(320))
    r2_value = tl.where(tl.load($(candidate_vgt_ptr) + r2_z, dtype=tl.int1), 1.0, 0.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(320)])
    tl.store($(candidate_vto_copy_ptr) + r2_z, r2_value)
  }

def candidate3 : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  triton {
    r3_z = tl.arange($(1))
    r3_value = tl.load($(input1_ptr) + $(0), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(1)])
    tl.store($(candidate_vto_copy_5_ptr) + r3_z, r3_value)
  }

def candidate4 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  triton {
    r4_row = tl.arange($(96))
    r4_col = tl.arange($(1024))
    r4_lane = tl.arange($(64))
    r4_left = tl.load($(input0_ptr) + ((((((r4_row[:, None] * $(64)) + r4_lane[None, :]) / $(64)) % $(320)) * $(64)) + (((r4_row[:, None] * $(64)) + r4_lane[None, :]) % $(64))), dtype=tl.bfloat16)
    r4_right = tl.load($(candidate_vmul_ptr) + (((r4_col[None, :] % $(1024)) * $(64)) + (r4_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r4_value = tl.dot(r4_left, r4_right)
    r4_value = r4_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_4_ptr) + ((r4_row[:, None] * $(1024)) + r4_col[None, :]), r4_value)
  }

def candidate5 : ComputeKernel :=
  let candidate_vmm_4_ptr : RegionName := "candidate_vmm_4"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  triton {
    r5_z = tl.arange($(98304))
    r5_value = tl.load($(candidate_vmm_4_ptr) + ((((r5_z / $(1024)) % $(96)) * $(1024)) + (r5_z % $(1024))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(98304)])
    tl.store($(candidate_vto_copy_6_ptr) + r5_z, r5_value)
  }

def candidate6 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmax_5_value_ptr : RegionName := "candidate_vmax_5_value"
  triton {
    r6_z = tl.arange($(96))
    r6_lane = tl.arange($(1024))
    r6_row_values = tl.load($(candidate_vto_copy_6_ptr) + ((r6_z[:, None] * $(1024)) + (r6_lane[None, :] % $(1024))), dtype=tl.float32)
    r6_value = tl.max(r6_row_values, axis=1)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(96)])
    tl.store($(candidate_vmax_5_value_ptr) + r6_z, r6_value)
  }

def candidate7 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmax_5_index_ptr : RegionName := "candidate_vmax_5_index"
  triton {
    r7_z = tl.arange($(96))
    r7_lane = tl.arange($(1024))
    r7_row_values = tl.load($(candidate_vto_copy_6_ptr) + ((r7_z[:, None] * $(1024)) + (r7_lane[None, :] % $(1024))), dtype=tl.float32)
    r7_value = tl.argmax(r7_row_values, axis=1)
    r7_value = tl.cast(r7_value, tl.int64)
    r7_value = tl.broadcast_to(r7_value, [$(96)])
    tl.store($(candidate_vmax_5_index_ptr) + r7_z, r7_value)
  }

def candidate8 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmax_5_value_ptr : RegionName := "candidate_vmax_5_value"
  let candidate_vsub_12_ptr : RegionName := "candidate_vsub_12"
  triton {
    r8_z = tl.arange($(98304))
    r8_value = (tl.load($(candidate_vto_copy_6_ptr) + ((((r8_z / $(1024)) % $(96)) * $(1024)) + (r8_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_5_value_ptr) + ((r8_z / $(1024)) % $(96)), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(98304)])
    tl.store($(candidate_vsub_12_ptr) + r8_z, r8_value)
  }

def candidate9 : ComputeKernel :=
  let candidate_vsub_12_ptr : RegionName := "candidate_vsub_12"
  let candidate_vexp_4_ptr : RegionName := "candidate_vexp_4"
  triton {
    r9_z = tl.arange($(98304))
    r9_value = tl.exp(tl.load($(candidate_vsub_12_ptr) + ((((r9_z / $(1024)) % $(96)) * $(1024)) + (r9_z % $(1024))), dtype=tl.float32))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(98304)])
    tl.store($(candidate_vexp_4_ptr) + r9_z, r9_value)
  }

def candidate10 : ComputeKernel :=
  let candidate_vexp_4_ptr : RegionName := "candidate_vexp_4"
  let candidate_vsum_10_ptr : RegionName := "candidate_vsum_10"
  triton {
    r10_z = tl.arange($(96))
    r10_lane = tl.arange($(1024))
    r10_value = tl.sum(tl.load($(candidate_vexp_4_ptr) + ((r10_z[:, None] * $(1024)) + r10_lane[None, :]), dtype=tl.float32), axis=1)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(96)])
    tl.store($(candidate_vsum_10_ptr) + r10_z, r10_value)
  }

def candidate11 : ComputeKernel :=
  let candidate_vsum_10_ptr : RegionName := "candidate_vsum_10"
  let candidate_vlog_4_ptr : RegionName := "candidate_vlog_4"
  triton {
    r11_z = tl.arange($(96))
    r11_value = tl.log(tl.load($(candidate_vsum_10_ptr) + r11_z, dtype=tl.float32))
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(96)])
    tl.store($(candidate_vlog_4_ptr) + r11_z, r11_value)
  }

def candidate12 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vgather_4_ptr : RegionName := "candidate_vgather_4"
  triton {
    r12_z = tl.arange($(96))
    r12_value = tl.load($(candidate_vto_copy_6_ptr) + ((r12_z * $(1024)) + (tl.load($(parameter1_ptr) + r12_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(96)])
    tl.store($(candidate_vgather_4_ptr) + r12_z, r12_value)
  }

def candidate13 : ComputeKernel :=
  let candidate_vmax_5_value_ptr : RegionName := "candidate_vmax_5_value"
  let candidate_vgather_4_ptr : RegionName := "candidate_vgather_4"
  let candidate_vsub_13_ptr : RegionName := "candidate_vsub_13"
  triton {
    r13_z = tl.arange($(96))
    r13_value = (tl.load($(candidate_vgather_4_ptr) + r13_z, dtype=tl.float32) - tl.load($(candidate_vmax_5_value_ptr) + r13_z, dtype=tl.float32))
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(96)])
    tl.store($(candidate_vsub_13_ptr) + r13_z, r13_value)
  }

def candidate14 : ComputeKernel :=
  let candidate_vlog_4_ptr : RegionName := "candidate_vlog_4"
  let candidate_vsub_13_ptr : RegionName := "candidate_vsub_13"
  let candidate_vsub_14_ptr : RegionName := "candidate_vsub_14"
  triton {
    r14_z = tl.arange($(96))
    r14_value = (tl.load($(candidate_vsub_13_ptr) + r14_z, dtype=tl.float32) - tl.load($(candidate_vlog_4_ptr) + r14_z, dtype=tl.float32))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(96)])
    tl.store($(candidate_vsub_14_ptr) + r14_z, r14_value)
  }

def candidate15 : ComputeKernel :=
  let candidate_vsub_14_ptr : RegionName := "candidate_vsub_14"
  let candidate_vneg_4_ptr : RegionName := "candidate_vneg_4"
  triton {
    r15_z = tl.arange($(96))
    r15_value = -tl.load($(candidate_vsub_14_ptr) + r15_z, dtype=tl.float32)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(96)])
    tl.store($(candidate_vneg_4_ptr) + r15_z, r15_value)
  }

def candidate16 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vneg_4_ptr : RegionName := "candidate_vneg_4"
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  triton {
    r16_z = tl.arange($(96))
    r16_value = (tl.load($(candidate_vneg_4_ptr) + r16_z, dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + r16_z, dtype=tl.float32))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(96)])
    tl.store($(candidate_vmul_5_ptr) + r16_z, r16_value)
  }

def candidate17 : ComputeKernel :=
  let candidate_vmul_5_ptr : RegionName := "candidate_vmul_5"
  let candidate_vsum_11_ptr : RegionName := "candidate_vsum_11"
  triton {
    r17_z = tl.arange($(1))
    r17_lane = tl.arange($(96))
    r17_value = tl.sum(tl.load($(candidate_vmul_5_ptr) + r17_lane[None, :], dtype=tl.float32), axis=1)
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(1)])
    tl.store($(candidate_vsum_11_ptr) + r17_z, r17_value)
  }

def candidate18 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vsum_11_ptr : RegionName := "candidate_vsum_11"
  let candidate_vmul_6_ptr : RegionName := "candidate_vmul_6"
  triton {
    r18_z = tl.arange($(1))
    r18_value = (tl.load($(candidate_vsum_11_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r18_value = r18_value.to(tl.float32)
    r18_value = tl.broadcast_to(r18_value, [$(1)])
    tl.store($(candidate_vmul_6_ptr) + r18_z, r18_value)
  }

def candidate19 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  triton {
    r19_z = tl.arange($(1))
    r19_value = (1.0 * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r19_value = r19_value.to(tl.float32)
    r19_value = tl.broadcast_to(r19_value, [$(1)])
    tl.store($(candidate_vmul_7_ptr) + r19_z, r19_value)
  }

def candidate20 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_7_ptr : RegionName := "candidate_vmul_7"
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  triton {
    r20_z = tl.arange($(96))
    r20_value = (tl.load($(candidate_vmul_7_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + r20_z, dtype=tl.float32))
    r20_value = r20_value.to(tl.float32)
    r20_value = tl.broadcast_to(r20_value, [$(96)])
    tl.store($(candidate_vmul_8_ptr) + r20_z, r20_value)
  }

def candidate21 : ComputeKernel :=
  let candidate_vmul_8_ptr : RegionName := "candidate_vmul_8"
  let candidate_vneg_5_ptr : RegionName := "candidate_vneg_5"
  triton {
    r21_z = tl.arange($(96))
    r21_value = -tl.load($(candidate_vmul_8_ptr) + r21_z, dtype=tl.float32)
    r21_value = r21_value.to(tl.float32)
    r21_value = tl.broadcast_to(r21_value, [$(96)])
    tl.store($(candidate_vneg_5_ptr) + r21_z, r21_value)
  }

def candidate22 : ComputeKernel :=
  let candidate_vneg_5_ptr : RegionName := "candidate_vneg_5"
  let candidate_vneg_6_ptr : RegionName := "candidate_vneg_6"
  triton {
    r22_z = tl.arange($(96))
    r22_value = -tl.load($(candidate_vneg_5_ptr) + r22_z, dtype=tl.float32)
    r22_value = r22_value.to(tl.float32)
    r22_value = tl.broadcast_to(r22_value, [$(96)])
    tl.store($(candidate_vneg_6_ptr) + r22_z, r22_value)
  }

def candidate23 : ComputeKernel :=
  let candidate_vto_copy_6_ptr : RegionName := "candidate_vto_copy_6"
  let candidate_vmax_5_value_ptr : RegionName := "candidate_vmax_5_value"
  let candidate_vsub_15_ptr : RegionName := "candidate_vsub_15"
  triton {
    r23_z = tl.arange($(98304))
    r23_value = (tl.load($(candidate_vto_copy_6_ptr) + ((((r23_z / $(1024)) % $(96)) * $(1024)) + (r23_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_5_value_ptr) + ((r23_z / $(1024)) % $(96)), dtype=tl.float32))
    r23_value = r23_value.to(tl.float32)
    r23_value = tl.broadcast_to(r23_value, [$(98304)])
    tl.store($(candidate_vsub_15_ptr) + r23_z, r23_value)
  }

def candidate24 : ComputeKernel :=
  let candidate_vsub_15_ptr : RegionName := "candidate_vsub_15"
  let candidate_vexp_5_ptr : RegionName := "candidate_vexp_5"
  triton {
    r24_z = tl.arange($(98304))
    r24_value = tl.exp(tl.load($(candidate_vsub_15_ptr) + ((((r24_z / $(1024)) % $(96)) * $(1024)) + (r24_z % $(1024))), dtype=tl.float32))
    r24_value = r24_value.to(tl.float32)
    r24_value = tl.broadcast_to(r24_value, [$(98304)])
    tl.store($(candidate_vexp_5_ptr) + r24_z, r24_value)
  }

def candidate25 : ComputeKernel :=
  let candidate_vsum_10_ptr : RegionName := "candidate_vsum_10"
  let candidate_vneg_6_ptr : RegionName := "candidate_vneg_6"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r25_z = tl.arange($(96))
    r25_value = (tl.load($(candidate_vneg_6_ptr) + r25_z, dtype=tl.float32) / tl.load($(candidate_vsum_10_ptr) + r25_z, dtype=tl.float32))
    r25_value = r25_value.to(tl.float32)
    r25_value = tl.broadcast_to(r25_value, [$(96)])
    tl.store($(candidate_vdiv_ptr) + r25_z, r25_value)
  }

def candidate26 : ComputeKernel :=
  let candidate_vexp_5_ptr : RegionName := "candidate_vexp_5"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  triton {
    r26_z = tl.arange($(98304))
    r26_value = (tl.load($(candidate_vdiv_ptr) + ((r26_z / $(1024)) % $(96)), dtype=tl.float32) * tl.load($(candidate_vexp_5_ptr) + ((((r26_z / $(1024)) % $(96)) * $(1024)) + (r26_z % $(1024))), dtype=tl.float32))
    r26_value = r26_value.to(tl.float32)
    r26_value = tl.broadcast_to(r26_value, [$(98304)])
    tl.store($(candidate_vmul_9_ptr) + r26_z, r26_value)
  }

def candidate27 : ComputeKernel :=
  let candidate_vmul_9_ptr : RegionName := "candidate_vmul_9"
  let candidate_vneg_7_ptr : RegionName := "candidate_vneg_7"
  triton {
    r27_z = tl.arange($(98304))
    r27_value = -tl.load($(candidate_vmul_9_ptr) + ((((r27_z / $(1024)) % $(96)) * $(1024)) + (r27_z % $(1024))), dtype=tl.float32)
    r27_value = r27_value.to(tl.float32)
    r27_value = tl.broadcast_to(r27_value, [$(98304)])
    tl.store($(candidate_vneg_7_ptr) + r27_z, r27_value)
  }

def candidate28 : ComputeKernel :=
  let candidate_vneg_7_ptr : RegionName := "candidate_vneg_7"
  let candidate_vsum_12_ptr : RegionName := "candidate_vsum_12"
  triton {
    r28_z = tl.arange($(96))
    r28_lane = tl.arange($(1024))
    r28_value = tl.sum(tl.load($(candidate_vneg_7_ptr) + ((r28_z[:, None] * $(1024)) + r28_lane[None, :]), dtype=tl.float32), axis=1)
    r28_value = r28_value.to(tl.float32)
    r28_value = tl.broadcast_to(r28_value, [$(96)])
    tl.store($(candidate_vsum_12_ptr) + r28_z, r28_value)
  }

def candidate29 : ComputeKernel :=
  let candidate_vneg_6_ptr : RegionName := "candidate_vneg_6"
  let candidate_vsum_12_ptr : RegionName := "candidate_vsum_12"
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  triton {
    r29_z = tl.arange($(96))
    r29_value = (tl.load($(candidate_vneg_6_ptr) + r29_z, dtype=tl.float32) + tl.load($(candidate_vsum_12_ptr) + r29_z, dtype=tl.float32))
    r29_value = r29_value.to(tl.float32)
    r29_value = tl.broadcast_to(r29_value, [$(96)])
    tl.store($(candidate_vadd_4_ptr) + r29_z, r29_value)
  }

def candidate30 : ComputeKernel :=
  let candidate_vneg_7_ptr : RegionName := "candidate_vneg_7"
  let candidate_vneg_8_ptr : RegionName := "candidate_vneg_8"
  triton {
    r30_z = tl.arange($(98304))
    r30_value = -tl.load($(candidate_vneg_7_ptr) + ((((r30_z / $(1024)) % $(96)) * $(1024)) + (r30_z % $(1024))), dtype=tl.float32)
    r30_value = r30_value.to(tl.float32)
    r30_value = tl.broadcast_to(r30_value, [$(98304)])
    tl.store($(candidate_vneg_8_ptr) + r30_z, r30_value)
  }

def candidate31 : ComputeKernel :=
  let candidate_vneg_5_ptr : RegionName := "candidate_vneg_5"
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  triton {
    r31_z = tl.arange($(96))
    r31_value = tl.broadcast_to(0.0, [$(96)])
    for r31_lane in range($(1)) {
      r31_value = tl.where(tl.full([], $(0), dtype=tl.int64) == tl.cast($(0), tl.int64), (r31_value + tl.load($(candidate_vneg_5_ptr) + ((r31_z + r31_lane) % $(96)), dtype=tl.float32)), r31_value)
    }
    r31_value = r31_value.to(tl.float32)
    r31_value = tl.broadcast_to(r31_value, [$(96)])
    tl.store($(candidate_vscatter_add_ptr) + r31_z, r31_value)
  }

def candidate32 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vneg_8_ptr : RegionName := "candidate_vneg_8"
  let candidate_vgather_5_ptr : RegionName := "candidate_vgather_5"
  triton {
    r32_z = tl.arange($(96))
    r32_value = tl.load($(candidate_vneg_8_ptr) + ((r32_z * $(1024)) + (tl.load($(parameter1_ptr) + r32_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r32_value = r32_value.to(tl.float32)
    r32_value = tl.broadcast_to(r32_value, [$(96)])
    tl.store($(candidate_vgather_5_ptr) + r32_z, r32_value)
  }

def candidate33 : ComputeKernel :=
  let candidate_vscatter_add_ptr : RegionName := "candidate_vscatter_add"
  let candidate_vgather_5_ptr : RegionName := "candidate_vgather_5"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  triton {
    r33_z = tl.arange($(96))
    r33_value = (tl.load($(candidate_vscatter_add_ptr) + r33_z, dtype=tl.float32) + tl.load($(candidate_vgather_5_ptr) + r33_z, dtype=tl.float32))
    r33_value = r33_value.to(tl.float32)
    r33_value = tl.broadcast_to(r33_value, [$(96)])
    tl.store($(candidate_vadd_5_ptr) + r33_z, r33_value)
  }

def candidate34 : ComputeKernel :=
  let candidate_vneg_8_ptr : RegionName := "candidate_vneg_8"
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  triton {
    r34_z = tl.arange($(98304))
    r34_value = (tl.load($(candidate_vneg_8_ptr) + ((((r34_z / $(1024)) % $(96)) * $(1024)) + (r34_z % $(1024))), dtype=tl.float32) + 0.0)
    r34_value = r34_value.to(tl.float32)
    r34_value = tl.broadcast_to(r34_value, [$(98304)])
    tl.store($(candidate_vadd_6_ptr) + r34_z, r34_value)
  }

def candidate35 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  triton {
    r35_z = tl.arange($(98304))
    r35_value = tl.broadcast_to(tl.load($(candidate_vadd_6_ptr) + ((((r35_z / $(1024)) % $(96)) * $(1024)) + (r35_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r35_lane in range($(1)) {
      r35_value = tl.where(tl.load($(parameter1_ptr) + ((((r35_z / $(1024)) % $(96)) + r35_lane) % $(96)), dtype=tl.int64) == tl.cast((r35_z % $(1024)), tl.int64), tl.load($(candidate_vadd_5_ptr) + ((r35_z / $(1024)) % $(96)), dtype=tl.float32), r35_value)
    }
    r35_value = r35_value.to(tl.float32)
    r35_value = tl.broadcast_to(r35_value, [$(98304)])
    tl.store($(candidate_vscatter_ptr) + r35_z, r35_value)
  }

def candidate36 : ComputeKernel :=
  let candidate_vmax_5_index_ptr : RegionName := "candidate_vmax_5_index"
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vgather_6_ptr : RegionName := "candidate_vgather_6"
  triton {
    r36_z = tl.arange($(96))
    r36_value = tl.load($(candidate_vscatter_ptr) + ((r36_z * $(1024)) + (tl.load($(candidate_vmax_5_index_ptr) + r36_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r36_value = r36_value.to(tl.float32)
    r36_value = tl.broadcast_to(r36_value, [$(96)])
    tl.store($(candidate_vgather_6_ptr) + r36_z, r36_value)
  }

def candidate37 : ComputeKernel :=
  let candidate_vadd_4_ptr : RegionName := "candidate_vadd_4"
  let candidate_vgather_6_ptr : RegionName := "candidate_vgather_6"
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  triton {
    r37_z = tl.arange($(96))
    r37_value = (tl.load($(candidate_vgather_6_ptr) + r37_z, dtype=tl.float32) + tl.load($(candidate_vadd_4_ptr) + r37_z, dtype=tl.float32))
    r37_value = r37_value.to(tl.float32)
    r37_value = tl.broadcast_to(r37_value, [$(96)])
    tl.store($(candidate_vadd_7_ptr) + r37_z, r37_value)
  }

def candidate38 : ComputeKernel :=
  let candidate_vscatter_ptr : RegionName := "candidate_vscatter"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  triton {
    r38_z = tl.arange($(98304))
    r38_value = (tl.load($(candidate_vscatter_ptr) + ((((r38_z / $(1024)) % $(96)) * $(1024)) + (r38_z % $(1024))), dtype=tl.float32) + 0.0)
    r38_value = r38_value.to(tl.float32)
    r38_value = tl.broadcast_to(r38_value, [$(98304)])
    tl.store($(candidate_vadd_8_ptr) + r38_z, r38_value)
  }

def candidate39 : ComputeKernel :=
  let candidate_vmax_5_index_ptr : RegionName := "candidate_vmax_5_index"
  let candidate_vadd_7_ptr : RegionName := "candidate_vadd_7"
  let candidate_vadd_8_ptr : RegionName := "candidate_vadd_8"
  let candidate_vscatter_1_ptr : RegionName := "candidate_vscatter_1"
  triton {
    r39_z = tl.arange($(98304))
    r39_value = tl.broadcast_to(tl.load($(candidate_vadd_8_ptr) + ((((r39_z / $(1024)) % $(96)) * $(1024)) + (r39_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r39_lane in range($(1)) {
      r39_value = tl.where(tl.load($(candidate_vmax_5_index_ptr) + ((r39_z / $(1024)) % $(96)), dtype=tl.int64) == tl.cast((r39_z % $(1024)), tl.int64), tl.load($(candidate_vadd_7_ptr) + ((r39_z / $(1024)) % $(96)), dtype=tl.float32), r39_value)
    }
    r39_value = r39_value.to(tl.float32)
    r39_value = tl.broadcast_to(r39_value, [$(98304)])
    tl.store($(candidate_vscatter_1_ptr) + r39_z, r39_value)
  }

def candidate40 : ComputeKernel :=
  let candidate_vscatter_1_ptr : RegionName := "candidate_vscatter_1"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  triton {
    r40_z = tl.arange($(98304))
    r40_value = tl.load($(candidate_vscatter_1_ptr) + ((((r40_z / $(1024)) % $(96)) * $(1024)) + (r40_z % $(1024))), dtype=tl.float32)
    r40_value = r40_value.to(tl.bfloat16)
    r40_value = tl.broadcast_to(r40_value, [$(98304)])
    tl.store($(candidate_vto_copy_7_ptr) + r40_z, r40_value)
  }

def candidate41 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  triton {
    r41_row = tl.arange($(96))
    r41_col = tl.arange($(64))
    r41_lane = tl.arange($(1024))
    r41_left = tl.load($(candidate_vto_copy_7_ptr) + (((r41_row[:, None] % $(96)) * $(1024)) + (r41_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r41_right = tl.load($(candidate_vmul_ptr) + (((r41_lane[:, None] % $(1024)) * $(64)) + (r41_col[None, :] % $(64))), dtype=tl.bfloat16)
    r41_value = tl.dot(r41_left, r41_right)
    r41_value = r41_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_5_ptr) + ((r41_row[:, None] * $(64)) + r41_col[None, :]), r41_value)
  }

def candidate42 : ComputeKernel :=
  let candidate_vmm_5_ptr : RegionName := "candidate_vmm_5"
  let candidate_vslice_scatter_ptr : RegionName := "candidate_vslice_scatter"
  triton {
    r42_z = tl.arange($(20480))
    r42_value = tl.where(((((r42_z / $(64)) % $(320)) >= $(0)) & (((r42_z / $(64)) % $(320)) < $(96)) & ((((r42_z / $(64)) % $(320)) - $(0)) % $(1) == $(0))), tl.load($(candidate_vmm_5_ptr) + ((((((r42_z / $(64)) % $(320)) - $(0)) % $(96)) * $(64)) + (r42_z % $(64))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r42_value = r42_value.to(tl.bfloat16)
    r42_value = tl.broadcast_to(r42_value, [$(20480)])
    tl.store($(candidate_vslice_scatter_ptr) + r42_z, r42_value)
  }

def candidate43 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  triton {
    r43_row = tl.arange($(96))
    r43_col = tl.arange($(1024))
    r43_lane = tl.arange($(64))
    r43_left = tl.load($(input0_ptr) + ((((((r43_row[:, None] * $(64)) + r43_lane[None, :] + $(6144)) / $(64)) % $(320)) * $(64)) + (((r43_row[:, None] * $(64)) + r43_lane[None, :] + $(6144)) % $(64))), dtype=tl.bfloat16)
    r43_right = tl.load($(candidate_vmul_ptr) + (((r43_col[None, :] % $(1024)) * $(64)) + (r43_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r43_value = tl.dot(r43_left, r43_right)
    r43_value = r43_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_7_ptr) + ((r43_row[:, None] * $(1024)) + r43_col[None, :]), r43_value)
  }

def candidate44 : ComputeKernel :=
  let candidate_vmm_7_ptr : RegionName := "candidate_vmm_7"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  triton {
    r44_z = tl.arange($(98304))
    r44_value = tl.load($(candidate_vmm_7_ptr) + ((((r44_z / $(1024)) % $(96)) * $(1024)) + (r44_z % $(1024))), dtype=tl.bfloat16)
    r44_value = r44_value.to(tl.float32)
    r44_value = tl.broadcast_to(r44_value, [$(98304)])
    tl.store($(candidate_vto_copy_10_ptr) + r44_z, r44_value)
  }

def candidate45 : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vmax_6_value_ptr : RegionName := "candidate_vmax_6_value"
  triton {
    r45_z = tl.arange($(96))
    r45_lane = tl.arange($(1024))
    r45_row_values = tl.load($(candidate_vto_copy_10_ptr) + ((r45_z[:, None] * $(1024)) + (r45_lane[None, :] % $(1024))), dtype=tl.float32)
    r45_value = tl.max(r45_row_values, axis=1)
    r45_value = r45_value.to(tl.float32)
    r45_value = tl.broadcast_to(r45_value, [$(96)])
    tl.store($(candidate_vmax_6_value_ptr) + r45_z, r45_value)
  }

def candidate46 : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vmax_6_index_ptr : RegionName := "candidate_vmax_6_index"
  triton {
    r46_z = tl.arange($(96))
    r46_lane = tl.arange($(1024))
    r46_row_values = tl.load($(candidate_vto_copy_10_ptr) + ((r46_z[:, None] * $(1024)) + (r46_lane[None, :] % $(1024))), dtype=tl.float32)
    r46_value = tl.argmax(r46_row_values, axis=1)
    r46_value = tl.cast(r46_value, tl.int64)
    r46_value = tl.broadcast_to(r46_value, [$(96)])
    tl.store($(candidate_vmax_6_index_ptr) + r46_z, r46_value)
  }

def candidate47 : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vmax_6_value_ptr : RegionName := "candidate_vmax_6_value"
  let candidate_vsub_16_ptr : RegionName := "candidate_vsub_16"
  triton {
    r47_z = tl.arange($(98304))
    r47_value = (tl.load($(candidate_vto_copy_10_ptr) + ((((r47_z / $(1024)) % $(96)) * $(1024)) + (r47_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_6_value_ptr) + ((r47_z / $(1024)) % $(96)), dtype=tl.float32))
    r47_value = r47_value.to(tl.float32)
    r47_value = tl.broadcast_to(r47_value, [$(98304)])
    tl.store($(candidate_vsub_16_ptr) + r47_z, r47_value)
  }

def candidate48 : ComputeKernel :=
  let candidate_vsub_16_ptr : RegionName := "candidate_vsub_16"
  let candidate_vexp_6_ptr : RegionName := "candidate_vexp_6"
  triton {
    r48_z = tl.arange($(98304))
    r48_value = tl.exp(tl.load($(candidate_vsub_16_ptr) + ((((r48_z / $(1024)) % $(96)) * $(1024)) + (r48_z % $(1024))), dtype=tl.float32))
    r48_value = r48_value.to(tl.float32)
    r48_value = tl.broadcast_to(r48_value, [$(98304)])
    tl.store($(candidate_vexp_6_ptr) + r48_z, r48_value)
  }

def candidate49 : ComputeKernel :=
  let candidate_vexp_6_ptr : RegionName := "candidate_vexp_6"
  let candidate_vsum_13_ptr : RegionName := "candidate_vsum_13"
  triton {
    r49_z = tl.arange($(96))
    r49_lane = tl.arange($(1024))
    r49_value = tl.sum(tl.load($(candidate_vexp_6_ptr) + ((r49_z[:, None] * $(1024)) + r49_lane[None, :]), dtype=tl.float32), axis=1)
    r49_value = r49_value.to(tl.float32)
    r49_value = tl.broadcast_to(r49_value, [$(96)])
    tl.store($(candidate_vsum_13_ptr) + r49_z, r49_value)
  }

def candidate50 : ComputeKernel :=
  let candidate_vsum_13_ptr : RegionName := "candidate_vsum_13"
  let candidate_vlog_5_ptr : RegionName := "candidate_vlog_5"
  triton {
    r50_z = tl.arange($(96))
    r50_value = tl.log(tl.load($(candidate_vsum_13_ptr) + r50_z, dtype=tl.float32))
    r50_value = r50_value.to(tl.float32)
    r50_value = tl.broadcast_to(r50_value, [$(96)])
    tl.store($(candidate_vlog_5_ptr) + r50_z, r50_value)
  }

def candidate51 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vgather_7_ptr : RegionName := "candidate_vgather_7"
  triton {
    r51_z = tl.arange($(96))
    r51_value = tl.load($(candidate_vto_copy_10_ptr) + ((r51_z * $(1024)) + (tl.load($(parameter1_ptr) + (r51_z + $(96)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r51_value = r51_value.to(tl.float32)
    r51_value = tl.broadcast_to(r51_value, [$(96)])
    tl.store($(candidate_vgather_7_ptr) + r51_z, r51_value)
  }

def candidate52 : ComputeKernel :=
  let candidate_vmax_6_value_ptr : RegionName := "candidate_vmax_6_value"
  let candidate_vgather_7_ptr : RegionName := "candidate_vgather_7"
  let candidate_vsub_17_ptr : RegionName := "candidate_vsub_17"
  triton {
    r52_z = tl.arange($(96))
    r52_value = (tl.load($(candidate_vgather_7_ptr) + r52_z, dtype=tl.float32) - tl.load($(candidate_vmax_6_value_ptr) + r52_z, dtype=tl.float32))
    r52_value = r52_value.to(tl.float32)
    r52_value = tl.broadcast_to(r52_value, [$(96)])
    tl.store($(candidate_vsub_17_ptr) + r52_z, r52_value)
  }

def candidate53 : ComputeKernel :=
  let candidate_vlog_5_ptr : RegionName := "candidate_vlog_5"
  let candidate_vsub_17_ptr : RegionName := "candidate_vsub_17"
  let candidate_vsub_18_ptr : RegionName := "candidate_vsub_18"
  triton {
    r53_z = tl.arange($(96))
    r53_value = (tl.load($(candidate_vsub_17_ptr) + r53_z, dtype=tl.float32) - tl.load($(candidate_vlog_5_ptr) + r53_z, dtype=tl.float32))
    r53_value = r53_value.to(tl.float32)
    r53_value = tl.broadcast_to(r53_value, [$(96)])
    tl.store($(candidate_vsub_18_ptr) + r53_z, r53_value)
  }

def candidate54 : ComputeKernel :=
  let candidate_vsub_18_ptr : RegionName := "candidate_vsub_18"
  let candidate_vneg_9_ptr : RegionName := "candidate_vneg_9"
  triton {
    r54_z = tl.arange($(96))
    r54_value = -tl.load($(candidate_vsub_18_ptr) + r54_z, dtype=tl.float32)
    r54_value = r54_value.to(tl.float32)
    r54_value = tl.broadcast_to(r54_value, [$(96)])
    tl.store($(candidate_vneg_9_ptr) + r54_z, r54_value)
  }

def candidate55 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vneg_9_ptr : RegionName := "candidate_vneg_9"
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  triton {
    r55_z = tl.arange($(96))
    r55_value = (tl.load($(candidate_vneg_9_ptr) + r55_z, dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r55_z + $(96)), dtype=tl.float32))
    r55_value = r55_value.to(tl.float32)
    r55_value = tl.broadcast_to(r55_value, [$(96)])
    tl.store($(candidate_vmul_10_ptr) + r55_z, r55_value)
  }

def candidate56 : ComputeKernel :=
  let candidate_vmul_10_ptr : RegionName := "candidate_vmul_10"
  let candidate_vsum_14_ptr : RegionName := "candidate_vsum_14"
  triton {
    r56_z = tl.arange($(1))
    r56_lane = tl.arange($(96))
    r56_value = tl.sum(tl.load($(candidate_vmul_10_ptr) + r56_lane[None, :], dtype=tl.float32), axis=1)
    r56_value = r56_value.to(tl.float32)
    r56_value = tl.broadcast_to(r56_value, [$(1)])
    tl.store($(candidate_vsum_14_ptr) + r56_z, r56_value)
  }

def candidate57 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vsum_14_ptr : RegionName := "candidate_vsum_14"
  let candidate_vmul_11_ptr : RegionName := "candidate_vmul_11"
  triton {
    r57_z = tl.arange($(1))
    r57_value = (tl.load($(candidate_vsum_14_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r57_value = r57_value.to(tl.float32)
    r57_value = tl.broadcast_to(r57_value, [$(1)])
    tl.store($(candidate_vmul_11_ptr) + r57_z, r57_value)
  }

def candidate58 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  triton {
    r58_z = tl.arange($(1))
    r58_value = (1.0 * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r58_value = r58_value.to(tl.float32)
    r58_value = tl.broadcast_to(r58_value, [$(1)])
    tl.store($(candidate_vmul_12_ptr) + r58_z, r58_value)
  }

def candidate59 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_12_ptr : RegionName := "candidate_vmul_12"
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  triton {
    r59_z = tl.arange($(96))
    r59_value = (tl.load($(candidate_vmul_12_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r59_z + $(96)), dtype=tl.float32))
    r59_value = r59_value.to(tl.float32)
    r59_value = tl.broadcast_to(r59_value, [$(96)])
    tl.store($(candidate_vmul_13_ptr) + r59_z, r59_value)
  }

def candidate60 : ComputeKernel :=
  let candidate_vmul_13_ptr : RegionName := "candidate_vmul_13"
  let candidate_vneg_10_ptr : RegionName := "candidate_vneg_10"
  triton {
    r60_z = tl.arange($(96))
    r60_value = -tl.load($(candidate_vmul_13_ptr) + r60_z, dtype=tl.float32)
    r60_value = r60_value.to(tl.float32)
    r60_value = tl.broadcast_to(r60_value, [$(96)])
    tl.store($(candidate_vneg_10_ptr) + r60_z, r60_value)
  }

def candidate61 : ComputeKernel :=
  let candidate_vneg_10_ptr : RegionName := "candidate_vneg_10"
  let candidate_vneg_11_ptr : RegionName := "candidate_vneg_11"
  triton {
    r61_z = tl.arange($(96))
    r61_value = -tl.load($(candidate_vneg_10_ptr) + r61_z, dtype=tl.float32)
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(96)])
    tl.store($(candidate_vneg_11_ptr) + r61_z, r61_value)
  }

def candidate62 : ComputeKernel :=
  let candidate_vto_copy_10_ptr : RegionName := "candidate_vto_copy_10"
  let candidate_vmax_6_value_ptr : RegionName := "candidate_vmax_6_value"
  let candidate_vsub_19_ptr : RegionName := "candidate_vsub_19"
  triton {
    r62_z = tl.arange($(98304))
    r62_value = (tl.load($(candidate_vto_copy_10_ptr) + ((((r62_z / $(1024)) % $(96)) * $(1024)) + (r62_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_6_value_ptr) + ((r62_z / $(1024)) % $(96)), dtype=tl.float32))
    r62_value = r62_value.to(tl.float32)
    r62_value = tl.broadcast_to(r62_value, [$(98304)])
    tl.store($(candidate_vsub_19_ptr) + r62_z, r62_value)
  }

def candidate63 : ComputeKernel :=
  let candidate_vsub_19_ptr : RegionName := "candidate_vsub_19"
  let candidate_vexp_7_ptr : RegionName := "candidate_vexp_7"
  triton {
    r63_z = tl.arange($(98304))
    r63_value = tl.exp(tl.load($(candidate_vsub_19_ptr) + ((((r63_z / $(1024)) % $(96)) * $(1024)) + (r63_z % $(1024))), dtype=tl.float32))
    r63_value = r63_value.to(tl.float32)
    r63_value = tl.broadcast_to(r63_value, [$(98304)])
    tl.store($(candidate_vexp_7_ptr) + r63_z, r63_value)
  }

def candidate64 : ComputeKernel :=
  let candidate_vsum_13_ptr : RegionName := "candidate_vsum_13"
  let candidate_vneg_11_ptr : RegionName := "candidate_vneg_11"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  triton {
    r64_z = tl.arange($(96))
    r64_value = (tl.load($(candidate_vneg_11_ptr) + r64_z, dtype=tl.float32) / tl.load($(candidate_vsum_13_ptr) + r64_z, dtype=tl.float32))
    r64_value = r64_value.to(tl.float32)
    r64_value = tl.broadcast_to(r64_value, [$(96)])
    tl.store($(candidate_vdiv_1_ptr) + r64_z, r64_value)
  }

def candidate65 : ComputeKernel :=
  let candidate_vexp_7_ptr : RegionName := "candidate_vexp_7"
  let candidate_vdiv_1_ptr : RegionName := "candidate_vdiv_1"
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  triton {
    r65_z = tl.arange($(98304))
    r65_value = (tl.load($(candidate_vdiv_1_ptr) + ((r65_z / $(1024)) % $(96)), dtype=tl.float32) * tl.load($(candidate_vexp_7_ptr) + ((((r65_z / $(1024)) % $(96)) * $(1024)) + (r65_z % $(1024))), dtype=tl.float32))
    r65_value = r65_value.to(tl.float32)
    r65_value = tl.broadcast_to(r65_value, [$(98304)])
    tl.store($(candidate_vmul_14_ptr) + r65_z, r65_value)
  }

def candidate66 : ComputeKernel :=
  let candidate_vmul_14_ptr : RegionName := "candidate_vmul_14"
  let candidate_vneg_12_ptr : RegionName := "candidate_vneg_12"
  triton {
    r66_z = tl.arange($(98304))
    r66_value = -tl.load($(candidate_vmul_14_ptr) + ((((r66_z / $(1024)) % $(96)) * $(1024)) + (r66_z % $(1024))), dtype=tl.float32)
    r66_value = r66_value.to(tl.float32)
    r66_value = tl.broadcast_to(r66_value, [$(98304)])
    tl.store($(candidate_vneg_12_ptr) + r66_z, r66_value)
  }

def candidate67 : ComputeKernel :=
  let candidate_vneg_12_ptr : RegionName := "candidate_vneg_12"
  let candidate_vsum_15_ptr : RegionName := "candidate_vsum_15"
  triton {
    r67_z = tl.arange($(96))
    r67_lane = tl.arange($(1024))
    r67_value = tl.sum(tl.load($(candidate_vneg_12_ptr) + ((r67_z[:, None] * $(1024)) + r67_lane[None, :]), dtype=tl.float32), axis=1)
    r67_value = r67_value.to(tl.float32)
    r67_value = tl.broadcast_to(r67_value, [$(96)])
    tl.store($(candidate_vsum_15_ptr) + r67_z, r67_value)
  }

def candidate68 : ComputeKernel :=
  let candidate_vneg_11_ptr : RegionName := "candidate_vneg_11"
  let candidate_vsum_15_ptr : RegionName := "candidate_vsum_15"
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  triton {
    r68_z = tl.arange($(96))
    r68_value = (tl.load($(candidate_vneg_11_ptr) + r68_z, dtype=tl.float32) + tl.load($(candidate_vsum_15_ptr) + r68_z, dtype=tl.float32))
    r68_value = r68_value.to(tl.float32)
    r68_value = tl.broadcast_to(r68_value, [$(96)])
    tl.store($(candidate_vadd_10_ptr) + r68_z, r68_value)
  }

def candidate69 : ComputeKernel :=
  let candidate_vneg_12_ptr : RegionName := "candidate_vneg_12"
  let candidate_vneg_13_ptr : RegionName := "candidate_vneg_13"
  triton {
    r69_z = tl.arange($(98304))
    r69_value = -tl.load($(candidate_vneg_12_ptr) + ((((r69_z / $(1024)) % $(96)) * $(1024)) + (r69_z % $(1024))), dtype=tl.float32)
    r69_value = r69_value.to(tl.float32)
    r69_value = tl.broadcast_to(r69_value, [$(98304)])
    tl.store($(candidate_vneg_13_ptr) + r69_z, r69_value)
  }

def candidate70 : ComputeKernel :=
  let candidate_vneg_10_ptr : RegionName := "candidate_vneg_10"
  let candidate_vscatter_add_1_ptr : RegionName := "candidate_vscatter_add_1"
  triton {
    r70_z = tl.arange($(96))
    r70_value = tl.broadcast_to(0.0, [$(96)])
    for r70_lane in range($(1)) {
      r70_value = tl.where(tl.full([], $(0), dtype=tl.int64) == tl.cast($(0), tl.int64), (r70_value + tl.load($(candidate_vneg_10_ptr) + ((r70_z + r70_lane) % $(96)), dtype=tl.float32)), r70_value)
    }
    r70_value = r70_value.to(tl.float32)
    r70_value = tl.broadcast_to(r70_value, [$(96)])
    tl.store($(candidate_vscatter_add_1_ptr) + r70_z, r70_value)
  }

def candidate71 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vneg_13_ptr : RegionName := "candidate_vneg_13"
  let candidate_vgather_8_ptr : RegionName := "candidate_vgather_8"
  triton {
    r71_z = tl.arange($(96))
    r71_value = tl.load($(candidate_vneg_13_ptr) + ((r71_z * $(1024)) + (tl.load($(parameter1_ptr) + (r71_z + $(96)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r71_value = r71_value.to(tl.float32)
    r71_value = tl.broadcast_to(r71_value, [$(96)])
    tl.store($(candidate_vgather_8_ptr) + r71_z, r71_value)
  }

def candidate72 : ComputeKernel :=
  let candidate_vscatter_add_1_ptr : RegionName := "candidate_vscatter_add_1"
  let candidate_vgather_8_ptr : RegionName := "candidate_vgather_8"
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  triton {
    r72_z = tl.arange($(96))
    r72_value = (tl.load($(candidate_vscatter_add_1_ptr) + r72_z, dtype=tl.float32) + tl.load($(candidate_vgather_8_ptr) + r72_z, dtype=tl.float32))
    r72_value = r72_value.to(tl.float32)
    r72_value = tl.broadcast_to(r72_value, [$(96)])
    tl.store($(candidate_vadd_11_ptr) + r72_z, r72_value)
  }

def candidate73 : ComputeKernel :=
  let candidate_vneg_13_ptr : RegionName := "candidate_vneg_13"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  triton {
    r73_z = tl.arange($(98304))
    r73_value = (tl.load($(candidate_vneg_13_ptr) + ((((r73_z / $(1024)) % $(96)) * $(1024)) + (r73_z % $(1024))), dtype=tl.float32) + 0.0)
    r73_value = r73_value.to(tl.float32)
    r73_value = tl.broadcast_to(r73_value, [$(98304)])
    tl.store($(candidate_vadd_12_ptr) + r73_z, r73_value)
  }

def candidate74 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vadd_11_ptr : RegionName := "candidate_vadd_11"
  let candidate_vadd_12_ptr : RegionName := "candidate_vadd_12"
  let candidate_vscatter_2_ptr : RegionName := "candidate_vscatter_2"
  triton {
    r74_z = tl.arange($(98304))
    r74_value = tl.broadcast_to(tl.load($(candidate_vadd_12_ptr) + ((((r74_z / $(1024)) % $(96)) * $(1024)) + (r74_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r74_lane in range($(1)) {
      r74_value = tl.where(tl.load($(parameter1_ptr) + (((((r74_z / $(1024)) % $(96)) + r74_lane) % $(96)) + $(96)), dtype=tl.int64) == tl.cast((r74_z % $(1024)), tl.int64), tl.load($(candidate_vadd_11_ptr) + ((r74_z / $(1024)) % $(96)), dtype=tl.float32), r74_value)
    }
    r74_value = r74_value.to(tl.float32)
    r74_value = tl.broadcast_to(r74_value, [$(98304)])
    tl.store($(candidate_vscatter_2_ptr) + r74_z, r74_value)
  }

def candidate75 : ComputeKernel :=
  let candidate_vmax_6_index_ptr : RegionName := "candidate_vmax_6_index"
  let candidate_vscatter_2_ptr : RegionName := "candidate_vscatter_2"
  let candidate_vgather_9_ptr : RegionName := "candidate_vgather_9"
  triton {
    r75_z = tl.arange($(96))
    r75_value = tl.load($(candidate_vscatter_2_ptr) + ((r75_z * $(1024)) + (tl.load($(candidate_vmax_6_index_ptr) + r75_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r75_value = r75_value.to(tl.float32)
    r75_value = tl.broadcast_to(r75_value, [$(96)])
    tl.store($(candidate_vgather_9_ptr) + r75_z, r75_value)
  }

def candidate76 : ComputeKernel :=
  let candidate_vadd_10_ptr : RegionName := "candidate_vadd_10"
  let candidate_vgather_9_ptr : RegionName := "candidate_vgather_9"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  triton {
    r76_z = tl.arange($(96))
    r76_value = (tl.load($(candidate_vgather_9_ptr) + r76_z, dtype=tl.float32) + tl.load($(candidate_vadd_10_ptr) + r76_z, dtype=tl.float32))
    r76_value = r76_value.to(tl.float32)
    r76_value = tl.broadcast_to(r76_value, [$(96)])
    tl.store($(candidate_vadd_13_ptr) + r76_z, r76_value)
  }

def candidate77 : ComputeKernel :=
  let candidate_vscatter_2_ptr : RegionName := "candidate_vscatter_2"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  triton {
    r77_z = tl.arange($(98304))
    r77_value = (tl.load($(candidate_vscatter_2_ptr) + ((((r77_z / $(1024)) % $(96)) * $(1024)) + (r77_z % $(1024))), dtype=tl.float32) + 0.0)
    r77_value = r77_value.to(tl.float32)
    r77_value = tl.broadcast_to(r77_value, [$(98304)])
    tl.store($(candidate_vadd_14_ptr) + r77_z, r77_value)
  }

def candidate78 : ComputeKernel :=
  let candidate_vmax_6_index_ptr : RegionName := "candidate_vmax_6_index"
  let candidate_vadd_13_ptr : RegionName := "candidate_vadd_13"
  let candidate_vadd_14_ptr : RegionName := "candidate_vadd_14"
  let candidate_vscatter_3_ptr : RegionName := "candidate_vscatter_3"
  triton {
    r78_z = tl.arange($(98304))
    r78_value = tl.broadcast_to(tl.load($(candidate_vadd_14_ptr) + ((((r78_z / $(1024)) % $(96)) * $(1024)) + (r78_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r78_lane in range($(1)) {
      r78_value = tl.where(tl.load($(candidate_vmax_6_index_ptr) + ((r78_z / $(1024)) % $(96)), dtype=tl.int64) == tl.cast((r78_z % $(1024)), tl.int64), tl.load($(candidate_vadd_13_ptr) + ((r78_z / $(1024)) % $(96)), dtype=tl.float32), r78_value)
    }
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(98304)])
    tl.store($(candidate_vscatter_3_ptr) + r78_z, r78_value)
  }

def candidate79 : ComputeKernel :=
  let candidate_vscatter_3_ptr : RegionName := "candidate_vscatter_3"
  let candidate_vto_copy_11_ptr : RegionName := "candidate_vto_copy_11"
  triton {
    r79_z = tl.arange($(98304))
    r79_value = tl.load($(candidate_vscatter_3_ptr) + ((((r79_z / $(1024)) % $(96)) * $(1024)) + (r79_z % $(1024))), dtype=tl.float32)
    r79_value = r79_value.to(tl.bfloat16)
    r79_value = tl.broadcast_to(r79_value, [$(98304)])
    tl.store($(candidate_vto_copy_11_ptr) + r79_z, r79_value)
  }

def candidate80 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_11_ptr : RegionName := "candidate_vto_copy_11"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  triton {
    r80_row = tl.arange($(96))
    r80_col = tl.arange($(64))
    r80_lane = tl.arange($(1024))
    r80_left = tl.load($(candidate_vto_copy_11_ptr) + (((r80_row[:, None] % $(96)) * $(1024)) + (r80_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r80_right = tl.load($(candidate_vmul_ptr) + (((r80_lane[:, None] % $(1024)) * $(64)) + (r80_col[None, :] % $(64))), dtype=tl.bfloat16)
    r80_value = tl.dot(r80_left, r80_right)
    r80_value = r80_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_8_ptr) + ((r80_row[:, None] * $(64)) + r80_col[None, :]), r80_value)
  }

def candidate81 : ComputeKernel :=
  let candidate_vslice_scatter_ptr : RegionName := "candidate_vslice_scatter"
  let candidate_vmm_8_ptr : RegionName := "candidate_vmm_8"
  let candidate_vslice_scatter_1_ptr : RegionName := "candidate_vslice_scatter_1"
  triton {
    r81_z = tl.arange($(20480))
    r81_value = tl.where(((((r81_z / $(64)) % $(320)) >= $(96)) & (((r81_z / $(64)) % $(320)) < $(192)) & ((((r81_z / $(64)) % $(320)) - $(96)) % $(1) == $(0))), tl.load($(candidate_vmm_8_ptr) + ((((((r81_z / $(64)) % $(320)) - $(96)) % $(96)) * $(64)) + (r81_z % $(64))), dtype=tl.bfloat16), tl.load($(candidate_vslice_scatter_ptr) + ((((r81_z / $(64)) % $(320)) * $(64)) + (r81_z % $(64))), dtype=tl.bfloat16))
    r81_value = r81_value.to(tl.bfloat16)
    r81_value = tl.broadcast_to(r81_value, [$(20480)])
    tl.store($(candidate_vslice_scatter_1_ptr) + r81_z, r81_value)
  }

def candidate82 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_10_ptr : RegionName := "candidate_vmm_10"
  triton {
    r82_row = tl.arange($(96))
    r82_col = tl.arange($(1024))
    r82_lane = tl.arange($(64))
    r82_left = tl.load($(input0_ptr) + ((((((r82_row[:, None] * $(64)) + r82_lane[None, :] + $(12288)) / $(64)) % $(320)) * $(64)) + (((r82_row[:, None] * $(64)) + r82_lane[None, :] + $(12288)) % $(64))), dtype=tl.bfloat16)
    r82_right = tl.load($(candidate_vmul_ptr) + (((r82_col[None, :] % $(1024)) * $(64)) + (r82_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r82_value = tl.dot(r82_left, r82_right)
    r82_value = r82_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_10_ptr) + ((r82_row[:, None] * $(1024)) + r82_col[None, :]), r82_value)
  }

def candidate83 : ComputeKernel :=
  let candidate_vmm_10_ptr : RegionName := "candidate_vmm_10"
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  triton {
    r83_z = tl.arange($(98304))
    r83_value = tl.load($(candidate_vmm_10_ptr) + ((((r83_z / $(1024)) % $(96)) * $(1024)) + (r83_z % $(1024))), dtype=tl.bfloat16)
    r83_value = r83_value.to(tl.float32)
    r83_value = tl.broadcast_to(r83_value, [$(98304)])
    tl.store($(candidate_vto_copy_14_ptr) + r83_z, r83_value)
  }

def candidate84 : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vmax_7_value_ptr : RegionName := "candidate_vmax_7_value"
  triton {
    r84_z = tl.arange($(96))
    r84_lane = tl.arange($(1024))
    r84_row_values = tl.load($(candidate_vto_copy_14_ptr) + ((r84_z[:, None] * $(1024)) + (r84_lane[None, :] % $(1024))), dtype=tl.float32)
    r84_value = tl.max(r84_row_values, axis=1)
    r84_value = r84_value.to(tl.float32)
    r84_value = tl.broadcast_to(r84_value, [$(96)])
    tl.store($(candidate_vmax_7_value_ptr) + r84_z, r84_value)
  }

def candidate85 : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vmax_7_index_ptr : RegionName := "candidate_vmax_7_index"
  triton {
    r85_z = tl.arange($(96))
    r85_lane = tl.arange($(1024))
    r85_row_values = tl.load($(candidate_vto_copy_14_ptr) + ((r85_z[:, None] * $(1024)) + (r85_lane[None, :] % $(1024))), dtype=tl.float32)
    r85_value = tl.argmax(r85_row_values, axis=1)
    r85_value = tl.cast(r85_value, tl.int64)
    r85_value = tl.broadcast_to(r85_value, [$(96)])
    tl.store($(candidate_vmax_7_index_ptr) + r85_z, r85_value)
  }

def candidate86 : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vmax_7_value_ptr : RegionName := "candidate_vmax_7_value"
  let candidate_vsub_20_ptr : RegionName := "candidate_vsub_20"
  triton {
    r86_z = tl.arange($(98304))
    r86_value = (tl.load($(candidate_vto_copy_14_ptr) + ((((r86_z / $(1024)) % $(96)) * $(1024)) + (r86_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_7_value_ptr) + ((r86_z / $(1024)) % $(96)), dtype=tl.float32))
    r86_value = r86_value.to(tl.float32)
    r86_value = tl.broadcast_to(r86_value, [$(98304)])
    tl.store($(candidate_vsub_20_ptr) + r86_z, r86_value)
  }

def candidate87 : ComputeKernel :=
  let candidate_vsub_20_ptr : RegionName := "candidate_vsub_20"
  let candidate_vexp_8_ptr : RegionName := "candidate_vexp_8"
  triton {
    r87_z = tl.arange($(98304))
    r87_value = tl.exp(tl.load($(candidate_vsub_20_ptr) + ((((r87_z / $(1024)) % $(96)) * $(1024)) + (r87_z % $(1024))), dtype=tl.float32))
    r87_value = r87_value.to(tl.float32)
    r87_value = tl.broadcast_to(r87_value, [$(98304)])
    tl.store($(candidate_vexp_8_ptr) + r87_z, r87_value)
  }

def candidate88 : ComputeKernel :=
  let candidate_vexp_8_ptr : RegionName := "candidate_vexp_8"
  let candidate_vsum_16_ptr : RegionName := "candidate_vsum_16"
  triton {
    r88_z = tl.arange($(96))
    r88_lane = tl.arange($(1024))
    r88_value = tl.sum(tl.load($(candidate_vexp_8_ptr) + ((r88_z[:, None] * $(1024)) + r88_lane[None, :]), dtype=tl.float32), axis=1)
    r88_value = r88_value.to(tl.float32)
    r88_value = tl.broadcast_to(r88_value, [$(96)])
    tl.store($(candidate_vsum_16_ptr) + r88_z, r88_value)
  }

def candidate89 : ComputeKernel :=
  let candidate_vsum_16_ptr : RegionName := "candidate_vsum_16"
  let candidate_vlog_6_ptr : RegionName := "candidate_vlog_6"
  triton {
    r89_z = tl.arange($(96))
    r89_value = tl.log(tl.load($(candidate_vsum_16_ptr) + r89_z, dtype=tl.float32))
    r89_value = r89_value.to(tl.float32)
    r89_value = tl.broadcast_to(r89_value, [$(96)])
    tl.store($(candidate_vlog_6_ptr) + r89_z, r89_value)
  }

def candidate90 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vgather_10_ptr : RegionName := "candidate_vgather_10"
  triton {
    r90_z = tl.arange($(96))
    r90_value = tl.load($(candidate_vto_copy_14_ptr) + ((r90_z * $(1024)) + (tl.load($(parameter1_ptr) + (r90_z + $(192)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r90_value = r90_value.to(tl.float32)
    r90_value = tl.broadcast_to(r90_value, [$(96)])
    tl.store($(candidate_vgather_10_ptr) + r90_z, r90_value)
  }

def candidate91 : ComputeKernel :=
  let candidate_vmax_7_value_ptr : RegionName := "candidate_vmax_7_value"
  let candidate_vgather_10_ptr : RegionName := "candidate_vgather_10"
  let candidate_vsub_21_ptr : RegionName := "candidate_vsub_21"
  triton {
    r91_z = tl.arange($(96))
    r91_value = (tl.load($(candidate_vgather_10_ptr) + r91_z, dtype=tl.float32) - tl.load($(candidate_vmax_7_value_ptr) + r91_z, dtype=tl.float32))
    r91_value = r91_value.to(tl.float32)
    r91_value = tl.broadcast_to(r91_value, [$(96)])
    tl.store($(candidate_vsub_21_ptr) + r91_z, r91_value)
  }

def candidate92 : ComputeKernel :=
  let candidate_vlog_6_ptr : RegionName := "candidate_vlog_6"
  let candidate_vsub_21_ptr : RegionName := "candidate_vsub_21"
  let candidate_vsub_22_ptr : RegionName := "candidate_vsub_22"
  triton {
    r92_z = tl.arange($(96))
    r92_value = (tl.load($(candidate_vsub_21_ptr) + r92_z, dtype=tl.float32) - tl.load($(candidate_vlog_6_ptr) + r92_z, dtype=tl.float32))
    r92_value = r92_value.to(tl.float32)
    r92_value = tl.broadcast_to(r92_value, [$(96)])
    tl.store($(candidate_vsub_22_ptr) + r92_z, r92_value)
  }

def candidate93 : ComputeKernel :=
  let candidate_vsub_22_ptr : RegionName := "candidate_vsub_22"
  let candidate_vneg_14_ptr : RegionName := "candidate_vneg_14"
  triton {
    r93_z = tl.arange($(96))
    r93_value = -tl.load($(candidate_vsub_22_ptr) + r93_z, dtype=tl.float32)
    r93_value = r93_value.to(tl.float32)
    r93_value = tl.broadcast_to(r93_value, [$(96)])
    tl.store($(candidate_vneg_14_ptr) + r93_z, r93_value)
  }

def candidate94 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vneg_14_ptr : RegionName := "candidate_vneg_14"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  triton {
    r94_z = tl.arange($(96))
    r94_value = (tl.load($(candidate_vneg_14_ptr) + r94_z, dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r94_z + $(192)), dtype=tl.float32))
    r94_value = r94_value.to(tl.float32)
    r94_value = tl.broadcast_to(r94_value, [$(96)])
    tl.store($(candidate_vmul_15_ptr) + r94_z, r94_value)
  }

def candidate95 : ComputeKernel :=
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vsum_17_ptr : RegionName := "candidate_vsum_17"
  triton {
    r95_z = tl.arange($(1))
    r95_lane = tl.arange($(96))
    r95_value = tl.sum(tl.load($(candidate_vmul_15_ptr) + r95_lane[None, :], dtype=tl.float32), axis=1)
    r95_value = r95_value.to(tl.float32)
    r95_value = tl.broadcast_to(r95_value, [$(1)])
    tl.store($(candidate_vsum_17_ptr) + r95_z, r95_value)
  }

def candidate96 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vsum_17_ptr : RegionName := "candidate_vsum_17"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  triton {
    r96_z = tl.arange($(1))
    r96_value = (tl.load($(candidate_vsum_17_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r96_value = r96_value.to(tl.float32)
    r96_value = tl.broadcast_to(r96_value, [$(1)])
    tl.store($(candidate_vmul_16_ptr) + r96_z, r96_value)
  }

def candidate97 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  triton {
    r97_z = tl.arange($(1))
    r97_value = (1.0 * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r97_value = r97_value.to(tl.float32)
    r97_value = tl.broadcast_to(r97_value, [$(1)])
    tl.store($(candidate_vmul_17_ptr) + r97_z, r97_value)
  }

def candidate98 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  triton {
    r98_z = tl.arange($(96))
    r98_value = (tl.load($(candidate_vmul_17_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r98_z + $(192)), dtype=tl.float32))
    r98_value = r98_value.to(tl.float32)
    r98_value = tl.broadcast_to(r98_value, [$(96)])
    tl.store($(candidate_vmul_18_ptr) + r98_z, r98_value)
  }

def candidate99 : ComputeKernel :=
  let candidate_vmul_18_ptr : RegionName := "candidate_vmul_18"
  let candidate_vneg_15_ptr : RegionName := "candidate_vneg_15"
  triton {
    r99_z = tl.arange($(96))
    r99_value = -tl.load($(candidate_vmul_18_ptr) + r99_z, dtype=tl.float32)
    r99_value = r99_value.to(tl.float32)
    r99_value = tl.broadcast_to(r99_value, [$(96)])
    tl.store($(candidate_vneg_15_ptr) + r99_z, r99_value)
  }

def candidate100 : ComputeKernel :=
  let candidate_vneg_15_ptr : RegionName := "candidate_vneg_15"
  let candidate_vneg_16_ptr : RegionName := "candidate_vneg_16"
  triton {
    r100_z = tl.arange($(96))
    r100_value = -tl.load($(candidate_vneg_15_ptr) + r100_z, dtype=tl.float32)
    r100_value = r100_value.to(tl.float32)
    r100_value = tl.broadcast_to(r100_value, [$(96)])
    tl.store($(candidate_vneg_16_ptr) + r100_z, r100_value)
  }

def candidate101 : ComputeKernel :=
  let candidate_vto_copy_14_ptr : RegionName := "candidate_vto_copy_14"
  let candidate_vmax_7_value_ptr : RegionName := "candidate_vmax_7_value"
  let candidate_vsub_23_ptr : RegionName := "candidate_vsub_23"
  triton {
    r101_z = tl.arange($(98304))
    r101_value = (tl.load($(candidate_vto_copy_14_ptr) + ((((r101_z / $(1024)) % $(96)) * $(1024)) + (r101_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_7_value_ptr) + ((r101_z / $(1024)) % $(96)), dtype=tl.float32))
    r101_value = r101_value.to(tl.float32)
    r101_value = tl.broadcast_to(r101_value, [$(98304)])
    tl.store($(candidate_vsub_23_ptr) + r101_z, r101_value)
  }

def candidate102 : ComputeKernel :=
  let candidate_vsub_23_ptr : RegionName := "candidate_vsub_23"
  let candidate_vexp_9_ptr : RegionName := "candidate_vexp_9"
  triton {
    r102_z = tl.arange($(98304))
    r102_value = tl.exp(tl.load($(candidate_vsub_23_ptr) + ((((r102_z / $(1024)) % $(96)) * $(1024)) + (r102_z % $(1024))), dtype=tl.float32))
    r102_value = r102_value.to(tl.float32)
    r102_value = tl.broadcast_to(r102_value, [$(98304)])
    tl.store($(candidate_vexp_9_ptr) + r102_z, r102_value)
  }

def candidate103 : ComputeKernel :=
  let candidate_vsum_16_ptr : RegionName := "candidate_vsum_16"
  let candidate_vneg_16_ptr : RegionName := "candidate_vneg_16"
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  triton {
    r103_z = tl.arange($(96))
    r103_value = (tl.load($(candidate_vneg_16_ptr) + r103_z, dtype=tl.float32) / tl.load($(candidate_vsum_16_ptr) + r103_z, dtype=tl.float32))
    r103_value = r103_value.to(tl.float32)
    r103_value = tl.broadcast_to(r103_value, [$(96)])
    tl.store($(candidate_vdiv_2_ptr) + r103_z, r103_value)
  }

def candidate104 : ComputeKernel :=
  let candidate_vexp_9_ptr : RegionName := "candidate_vexp_9"
  let candidate_vdiv_2_ptr : RegionName := "candidate_vdiv_2"
  let candidate_vmul_19_ptr : RegionName := "candidate_vmul_19"
  triton {
    r104_z = tl.arange($(98304))
    r104_value = (tl.load($(candidate_vdiv_2_ptr) + ((r104_z / $(1024)) % $(96)), dtype=tl.float32) * tl.load($(candidate_vexp_9_ptr) + ((((r104_z / $(1024)) % $(96)) * $(1024)) + (r104_z % $(1024))), dtype=tl.float32))
    r104_value = r104_value.to(tl.float32)
    r104_value = tl.broadcast_to(r104_value, [$(98304)])
    tl.store($(candidate_vmul_19_ptr) + r104_z, r104_value)
  }

def candidate105 : ComputeKernel :=
  let candidate_vmul_19_ptr : RegionName := "candidate_vmul_19"
  let candidate_vneg_17_ptr : RegionName := "candidate_vneg_17"
  triton {
    r105_z = tl.arange($(98304))
    r105_value = -tl.load($(candidate_vmul_19_ptr) + ((((r105_z / $(1024)) % $(96)) * $(1024)) + (r105_z % $(1024))), dtype=tl.float32)
    r105_value = r105_value.to(tl.float32)
    r105_value = tl.broadcast_to(r105_value, [$(98304)])
    tl.store($(candidate_vneg_17_ptr) + r105_z, r105_value)
  }

def candidate106 : ComputeKernel :=
  let candidate_vneg_17_ptr : RegionName := "candidate_vneg_17"
  let candidate_vsum_18_ptr : RegionName := "candidate_vsum_18"
  triton {
    r106_z = tl.arange($(96))
    r106_lane = tl.arange($(1024))
    r106_value = tl.sum(tl.load($(candidate_vneg_17_ptr) + ((r106_z[:, None] * $(1024)) + r106_lane[None, :]), dtype=tl.float32), axis=1)
    r106_value = r106_value.to(tl.float32)
    r106_value = tl.broadcast_to(r106_value, [$(96)])
    tl.store($(candidate_vsum_18_ptr) + r106_z, r106_value)
  }

def candidate107 : ComputeKernel :=
  let candidate_vneg_16_ptr : RegionName := "candidate_vneg_16"
  let candidate_vsum_18_ptr : RegionName := "candidate_vsum_18"
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  triton {
    r107_z = tl.arange($(96))
    r107_value = (tl.load($(candidate_vneg_16_ptr) + r107_z, dtype=tl.float32) + tl.load($(candidate_vsum_18_ptr) + r107_z, dtype=tl.float32))
    r107_value = r107_value.to(tl.float32)
    r107_value = tl.broadcast_to(r107_value, [$(96)])
    tl.store($(candidate_vadd_16_ptr) + r107_z, r107_value)
  }

def candidate108 : ComputeKernel :=
  let candidate_vneg_17_ptr : RegionName := "candidate_vneg_17"
  let candidate_vneg_18_ptr : RegionName := "candidate_vneg_18"
  triton {
    r108_z = tl.arange($(98304))
    r108_value = -tl.load($(candidate_vneg_17_ptr) + ((((r108_z / $(1024)) % $(96)) * $(1024)) + (r108_z % $(1024))), dtype=tl.float32)
    r108_value = r108_value.to(tl.float32)
    r108_value = tl.broadcast_to(r108_value, [$(98304)])
    tl.store($(candidate_vneg_18_ptr) + r108_z, r108_value)
  }

def candidate109 : ComputeKernel :=
  let candidate_vneg_15_ptr : RegionName := "candidate_vneg_15"
  let candidate_vscatter_add_2_ptr : RegionName := "candidate_vscatter_add_2"
  triton {
    r109_z = tl.arange($(96))
    r109_value = tl.broadcast_to(0.0, [$(96)])
    for r109_lane in range($(1)) {
      r109_value = tl.where(tl.full([], $(0), dtype=tl.int64) == tl.cast($(0), tl.int64), (r109_value + tl.load($(candidate_vneg_15_ptr) + ((r109_z + r109_lane) % $(96)), dtype=tl.float32)), r109_value)
    }
    r109_value = r109_value.to(tl.float32)
    r109_value = tl.broadcast_to(r109_value, [$(96)])
    tl.store($(candidate_vscatter_add_2_ptr) + r109_z, r109_value)
  }

def candidate110 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vneg_18_ptr : RegionName := "candidate_vneg_18"
  let candidate_vgather_11_ptr : RegionName := "candidate_vgather_11"
  triton {
    r110_z = tl.arange($(96))
    r110_value = tl.load($(candidate_vneg_18_ptr) + ((r110_z * $(1024)) + (tl.load($(parameter1_ptr) + (r110_z + $(192)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r110_value = r110_value.to(tl.float32)
    r110_value = tl.broadcast_to(r110_value, [$(96)])
    tl.store($(candidate_vgather_11_ptr) + r110_z, r110_value)
  }

def candidate111 : ComputeKernel :=
  let candidate_vscatter_add_2_ptr : RegionName := "candidate_vscatter_add_2"
  let candidate_vgather_11_ptr : RegionName := "candidate_vgather_11"
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  triton {
    r111_z = tl.arange($(96))
    r111_value = (tl.load($(candidate_vscatter_add_2_ptr) + r111_z, dtype=tl.float32) + tl.load($(candidate_vgather_11_ptr) + r111_z, dtype=tl.float32))
    r111_value = r111_value.to(tl.float32)
    r111_value = tl.broadcast_to(r111_value, [$(96)])
    tl.store($(candidate_vadd_17_ptr) + r111_z, r111_value)
  }

def candidate112 : ComputeKernel :=
  let candidate_vneg_18_ptr : RegionName := "candidate_vneg_18"
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  triton {
    r112_z = tl.arange($(98304))
    r112_value = (tl.load($(candidate_vneg_18_ptr) + ((((r112_z / $(1024)) % $(96)) * $(1024)) + (r112_z % $(1024))), dtype=tl.float32) + 0.0)
    r112_value = r112_value.to(tl.float32)
    r112_value = tl.broadcast_to(r112_value, [$(98304)])
    tl.store($(candidate_vadd_18_ptr) + r112_z, r112_value)
  }

def candidate113 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vadd_17_ptr : RegionName := "candidate_vadd_17"
  let candidate_vadd_18_ptr : RegionName := "candidate_vadd_18"
  let candidate_vscatter_4_ptr : RegionName := "candidate_vscatter_4"
  triton {
    r113_z = tl.arange($(98304))
    r113_value = tl.broadcast_to(tl.load($(candidate_vadd_18_ptr) + ((((r113_z / $(1024)) % $(96)) * $(1024)) + (r113_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r113_lane in range($(1)) {
      r113_value = tl.where(tl.load($(parameter1_ptr) + (((((r113_z / $(1024)) % $(96)) + r113_lane) % $(96)) + $(192)), dtype=tl.int64) == tl.cast((r113_z % $(1024)), tl.int64), tl.load($(candidate_vadd_17_ptr) + ((r113_z / $(1024)) % $(96)), dtype=tl.float32), r113_value)
    }
    r113_value = r113_value.to(tl.float32)
    r113_value = tl.broadcast_to(r113_value, [$(98304)])
    tl.store($(candidate_vscatter_4_ptr) + r113_z, r113_value)
  }

def candidate114 : ComputeKernel :=
  let candidate_vmax_7_index_ptr : RegionName := "candidate_vmax_7_index"
  let candidate_vscatter_4_ptr : RegionName := "candidate_vscatter_4"
  let candidate_vgather_12_ptr : RegionName := "candidate_vgather_12"
  triton {
    r114_z = tl.arange($(96))
    r114_value = tl.load($(candidate_vscatter_4_ptr) + ((r114_z * $(1024)) + (tl.load($(candidate_vmax_7_index_ptr) + r114_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r114_value = r114_value.to(tl.float32)
    r114_value = tl.broadcast_to(r114_value, [$(96)])
    tl.store($(candidate_vgather_12_ptr) + r114_z, r114_value)
  }

def candidate115 : ComputeKernel :=
  let candidate_vadd_16_ptr : RegionName := "candidate_vadd_16"
  let candidate_vgather_12_ptr : RegionName := "candidate_vgather_12"
  let candidate_vadd_19_ptr : RegionName := "candidate_vadd_19"
  triton {
    r115_z = tl.arange($(96))
    r115_value = (tl.load($(candidate_vgather_12_ptr) + r115_z, dtype=tl.float32) + tl.load($(candidate_vadd_16_ptr) + r115_z, dtype=tl.float32))
    r115_value = r115_value.to(tl.float32)
    r115_value = tl.broadcast_to(r115_value, [$(96)])
    tl.store($(candidate_vadd_19_ptr) + r115_z, r115_value)
  }

def candidate116 : ComputeKernel :=
  let candidate_vscatter_4_ptr : RegionName := "candidate_vscatter_4"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  triton {
    r116_z = tl.arange($(98304))
    r116_value = (tl.load($(candidate_vscatter_4_ptr) + ((((r116_z / $(1024)) % $(96)) * $(1024)) + (r116_z % $(1024))), dtype=tl.float32) + 0.0)
    r116_value = r116_value.to(tl.float32)
    r116_value = tl.broadcast_to(r116_value, [$(98304)])
    tl.store($(candidate_vadd_20_ptr) + r116_z, r116_value)
  }

def candidate117 : ComputeKernel :=
  let candidate_vmax_7_index_ptr : RegionName := "candidate_vmax_7_index"
  let candidate_vadd_19_ptr : RegionName := "candidate_vadd_19"
  let candidate_vadd_20_ptr : RegionName := "candidate_vadd_20"
  let candidate_vscatter_5_ptr : RegionName := "candidate_vscatter_5"
  triton {
    r117_z = tl.arange($(98304))
    r117_value = tl.broadcast_to(tl.load($(candidate_vadd_20_ptr) + ((((r117_z / $(1024)) % $(96)) * $(1024)) + (r117_z % $(1024))), dtype=tl.float32), [$(98304)])
    for r117_lane in range($(1)) {
      r117_value = tl.where(tl.load($(candidate_vmax_7_index_ptr) + ((r117_z / $(1024)) % $(96)), dtype=tl.int64) == tl.cast((r117_z % $(1024)), tl.int64), tl.load($(candidate_vadd_19_ptr) + ((r117_z / $(1024)) % $(96)), dtype=tl.float32), r117_value)
    }
    r117_value = r117_value.to(tl.float32)
    r117_value = tl.broadcast_to(r117_value, [$(98304)])
    tl.store($(candidate_vscatter_5_ptr) + r117_z, r117_value)
  }

def candidate118 : ComputeKernel :=
  let candidate_vscatter_5_ptr : RegionName := "candidate_vscatter_5"
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  triton {
    r118_z = tl.arange($(98304))
    r118_value = tl.load($(candidate_vscatter_5_ptr) + ((((r118_z / $(1024)) % $(96)) * $(1024)) + (r118_z % $(1024))), dtype=tl.float32)
    r118_value = r118_value.to(tl.bfloat16)
    r118_value = tl.broadcast_to(r118_value, [$(98304)])
    tl.store($(candidate_vto_copy_15_ptr) + r118_z, r118_value)
  }

def candidate119 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_15_ptr : RegionName := "candidate_vto_copy_15"
  let candidate_vmm_11_ptr : RegionName := "candidate_vmm_11"
  triton {
    r119_row = tl.arange($(96))
    r119_col = tl.arange($(64))
    r119_lane = tl.arange($(1024))
    r119_left = tl.load($(candidate_vto_copy_15_ptr) + (((r119_row[:, None] % $(96)) * $(1024)) + (r119_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r119_right = tl.load($(candidate_vmul_ptr) + (((r119_lane[:, None] % $(1024)) * $(64)) + (r119_col[None, :] % $(64))), dtype=tl.bfloat16)
    r119_value = tl.dot(r119_left, r119_right)
    r119_value = r119_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_11_ptr) + ((r119_row[:, None] * $(64)) + r119_col[None, :]), r119_value)
  }

def candidate120 : ComputeKernel :=
  let candidate_vslice_scatter_1_ptr : RegionName := "candidate_vslice_scatter_1"
  let candidate_vmm_11_ptr : RegionName := "candidate_vmm_11"
  let candidate_vslice_scatter_2_ptr : RegionName := "candidate_vslice_scatter_2"
  triton {
    r120_z = tl.arange($(20480))
    r120_value = tl.where(((((r120_z / $(64)) % $(320)) >= $(192)) & (((r120_z / $(64)) % $(320)) < $(288)) & ((((r120_z / $(64)) % $(320)) - $(192)) % $(1) == $(0))), tl.load($(candidate_vmm_11_ptr) + ((((((r120_z / $(64)) % $(320)) - $(192)) % $(96)) * $(64)) + (r120_z % $(64))), dtype=tl.bfloat16), tl.load($(candidate_vslice_scatter_1_ptr) + ((((r120_z / $(64)) % $(320)) * $(64)) + (r120_z % $(64))), dtype=tl.bfloat16))
    r120_value = r120_value.to(tl.bfloat16)
    r120_value = tl.broadcast_to(r120_value, [$(20480)])
    tl.store($(candidate_vslice_scatter_2_ptr) + r120_z, r120_value)
  }

def candidate121 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vmm_13_ptr : RegionName := "candidate_vmm_13"
  triton {
    r121_row = tl.arange($(32))
    r121_col = tl.arange($(1024))
    r121_lane = tl.arange($(64))
    r121_left = tl.load($(input0_ptr) + ((((((r121_row[:, None] * $(64)) + r121_lane[None, :] + $(18432)) / $(64)) % $(320)) * $(64)) + (((r121_row[:, None] * $(64)) + r121_lane[None, :] + $(18432)) % $(64))), dtype=tl.bfloat16)
    r121_right = tl.load($(candidate_vmul_ptr) + (((r121_col[None, :] % $(1024)) * $(64)) + (r121_lane[:, None] % $(64))), dtype=tl.bfloat16)
    r121_value = tl.dot(r121_left, r121_right)
    r121_value = r121_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_13_ptr) + ((r121_row[:, None] * $(1024)) + r121_col[None, :]), r121_value)
  }

def candidate122 : ComputeKernel :=
  let candidate_vmm_13_ptr : RegionName := "candidate_vmm_13"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  triton {
    r122_z = tl.arange($(32768))
    r122_value = tl.load($(candidate_vmm_13_ptr) + ((((r122_z / $(1024)) % $(32)) * $(1024)) + (r122_z % $(1024))), dtype=tl.bfloat16)
    r122_value = r122_value.to(tl.float32)
    r122_value = tl.broadcast_to(r122_value, [$(32768)])
    tl.store($(candidate_vto_copy_18_ptr) + r122_z, r122_value)
  }

def candidate123 : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmax_8_value_ptr : RegionName := "candidate_vmax_8_value"
  triton {
    r123_z = tl.arange($(32))
    r123_lane = tl.arange($(1024))
    r123_row_values = tl.load($(candidate_vto_copy_18_ptr) + ((r123_z[:, None] * $(1024)) + (r123_lane[None, :] % $(1024))), dtype=tl.float32)
    r123_value = tl.max(r123_row_values, axis=1)
    r123_value = r123_value.to(tl.float32)
    r123_value = tl.broadcast_to(r123_value, [$(32)])
    tl.store($(candidate_vmax_8_value_ptr) + r123_z, r123_value)
  }

def candidate124 : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmax_8_index_ptr : RegionName := "candidate_vmax_8_index"
  triton {
    r124_z = tl.arange($(32))
    r124_lane = tl.arange($(1024))
    r124_row_values = tl.load($(candidate_vto_copy_18_ptr) + ((r124_z[:, None] * $(1024)) + (r124_lane[None, :] % $(1024))), dtype=tl.float32)
    r124_value = tl.argmax(r124_row_values, axis=1)
    r124_value = tl.cast(r124_value, tl.int64)
    r124_value = tl.broadcast_to(r124_value, [$(32)])
    tl.store($(candidate_vmax_8_index_ptr) + r124_z, r124_value)
  }

def candidate125 : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmax_8_value_ptr : RegionName := "candidate_vmax_8_value"
  let candidate_vsub_24_ptr : RegionName := "candidate_vsub_24"
  triton {
    r125_z = tl.arange($(32768))
    r125_value = (tl.load($(candidate_vto_copy_18_ptr) + ((((r125_z / $(1024)) % $(32)) * $(1024)) + (r125_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_8_value_ptr) + ((r125_z / $(1024)) % $(32)), dtype=tl.float32))
    r125_value = r125_value.to(tl.float32)
    r125_value = tl.broadcast_to(r125_value, [$(32768)])
    tl.store($(candidate_vsub_24_ptr) + r125_z, r125_value)
  }

def candidate126 : ComputeKernel :=
  let candidate_vsub_24_ptr : RegionName := "candidate_vsub_24"
  let candidate_vexp_10_ptr : RegionName := "candidate_vexp_10"
  triton {
    r126_z = tl.arange($(32768))
    r126_value = tl.exp(tl.load($(candidate_vsub_24_ptr) + ((((r126_z / $(1024)) % $(32)) * $(1024)) + (r126_z % $(1024))), dtype=tl.float32))
    r126_value = r126_value.to(tl.float32)
    r126_value = tl.broadcast_to(r126_value, [$(32768)])
    tl.store($(candidate_vexp_10_ptr) + r126_z, r126_value)
  }

def candidate127 : ComputeKernel :=
  let candidate_vexp_10_ptr : RegionName := "candidate_vexp_10"
  let candidate_vsum_19_ptr : RegionName := "candidate_vsum_19"
  triton {
    r127_z = tl.arange($(32))
    r127_lane = tl.arange($(1024))
    r127_value = tl.sum(tl.load($(candidate_vexp_10_ptr) + ((r127_z[:, None] * $(1024)) + r127_lane[None, :]), dtype=tl.float32), axis=1)
    r127_value = r127_value.to(tl.float32)
    r127_value = tl.broadcast_to(r127_value, [$(32)])
    tl.store($(candidate_vsum_19_ptr) + r127_z, r127_value)
  }

def candidate128 : ComputeKernel :=
  let candidate_vsum_19_ptr : RegionName := "candidate_vsum_19"
  let candidate_vlog_7_ptr : RegionName := "candidate_vlog_7"
  triton {
    r128_z = tl.arange($(32))
    r128_value = tl.log(tl.load($(candidate_vsum_19_ptr) + r128_z, dtype=tl.float32))
    r128_value = r128_value.to(tl.float32)
    r128_value = tl.broadcast_to(r128_value, [$(32)])
    tl.store($(candidate_vlog_7_ptr) + r128_z, r128_value)
  }

def candidate129 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vgather_13_ptr : RegionName := "candidate_vgather_13"
  triton {
    r129_z = tl.arange($(32))
    r129_value = tl.load($(candidate_vto_copy_18_ptr) + ((r129_z * $(1024)) + (tl.load($(parameter1_ptr) + (r129_z + $(288)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r129_value = r129_value.to(tl.float32)
    r129_value = tl.broadcast_to(r129_value, [$(32)])
    tl.store($(candidate_vgather_13_ptr) + r129_z, r129_value)
  }

def candidate130 : ComputeKernel :=
  let candidate_vmax_8_value_ptr : RegionName := "candidate_vmax_8_value"
  let candidate_vgather_13_ptr : RegionName := "candidate_vgather_13"
  let candidate_vsub_25_ptr : RegionName := "candidate_vsub_25"
  triton {
    r130_z = tl.arange($(32))
    r130_value = (tl.load($(candidate_vgather_13_ptr) + r130_z, dtype=tl.float32) - tl.load($(candidate_vmax_8_value_ptr) + r130_z, dtype=tl.float32))
    r130_value = r130_value.to(tl.float32)
    r130_value = tl.broadcast_to(r130_value, [$(32)])
    tl.store($(candidate_vsub_25_ptr) + r130_z, r130_value)
  }

def candidate131 : ComputeKernel :=
  let candidate_vlog_7_ptr : RegionName := "candidate_vlog_7"
  let candidate_vsub_25_ptr : RegionName := "candidate_vsub_25"
  let candidate_vsub_26_ptr : RegionName := "candidate_vsub_26"
  triton {
    r131_z = tl.arange($(32))
    r131_value = (tl.load($(candidate_vsub_25_ptr) + r131_z, dtype=tl.float32) - tl.load($(candidate_vlog_7_ptr) + r131_z, dtype=tl.float32))
    r131_value = r131_value.to(tl.float32)
    r131_value = tl.broadcast_to(r131_value, [$(32)])
    tl.store($(candidate_vsub_26_ptr) + r131_z, r131_value)
  }

def candidate132 : ComputeKernel :=
  let candidate_vsub_26_ptr : RegionName := "candidate_vsub_26"
  let candidate_vneg_19_ptr : RegionName := "candidate_vneg_19"
  triton {
    r132_z = tl.arange($(32))
    r132_value = -tl.load($(candidate_vsub_26_ptr) + r132_z, dtype=tl.float32)
    r132_value = r132_value.to(tl.float32)
    r132_value = tl.broadcast_to(r132_value, [$(32)])
    tl.store($(candidate_vneg_19_ptr) + r132_z, r132_value)
  }

def candidate133 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vneg_19_ptr : RegionName := "candidate_vneg_19"
  let candidate_vmul_20_ptr : RegionName := "candidate_vmul_20"
  triton {
    r133_z = tl.arange($(32))
    r133_value = (tl.load($(candidate_vneg_19_ptr) + r133_z, dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r133_z + $(288)), dtype=tl.float32))
    r133_value = r133_value.to(tl.float32)
    r133_value = tl.broadcast_to(r133_value, [$(32)])
    tl.store($(candidate_vmul_20_ptr) + r133_z, r133_value)
  }

def candidate134 : ComputeKernel :=
  let candidate_vmul_20_ptr : RegionName := "candidate_vmul_20"
  let candidate_vsum_20_ptr : RegionName := "candidate_vsum_20"
  triton {
    r134_z = tl.arange($(1))
    r134_lane = tl.arange($(32))
    r134_value = tl.sum(tl.load($(candidate_vmul_20_ptr) + r134_lane[None, :], dtype=tl.float32), axis=1)
    r134_value = r134_value.to(tl.float32)
    r134_value = tl.broadcast_to(r134_value, [$(1)])
    tl.store($(candidate_vsum_20_ptr) + r134_z, r134_value)
  }

def candidate135 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vsum_20_ptr : RegionName := "candidate_vsum_20"
  let candidate_vmul_21_ptr : RegionName := "candidate_vmul_21"
  triton {
    r135_z = tl.arange($(1))
    r135_value = (tl.load($(candidate_vsum_20_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r135_value = r135_value.to(tl.float32)
    r135_value = tl.broadcast_to(r135_value, [$(1)])
    tl.store($(candidate_vmul_21_ptr) + r135_z, r135_value)
  }

def candidate136 : ComputeKernel :=
  let candidate_vto_copy_5_ptr : RegionName := "candidate_vto_copy_5"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  triton {
    r136_z = tl.arange($(1))
    r136_value = (1.0 * tl.load($(candidate_vto_copy_5_ptr) + $(0), dtype=tl.float32))
    r136_value = r136_value.to(tl.float32)
    r136_value = tl.broadcast_to(r136_value, [$(1)])
    tl.store($(candidate_vmul_22_ptr) + r136_z, r136_value)
  }

def candidate137 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_22_ptr : RegionName := "candidate_vmul_22"
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  triton {
    r137_z = tl.arange($(32))
    r137_value = (tl.load($(candidate_vmul_22_ptr) + $(0), dtype=tl.float32) * tl.load($(candidate_vto_copy_ptr) + (r137_z + $(288)), dtype=tl.float32))
    r137_value = r137_value.to(tl.float32)
    r137_value = tl.broadcast_to(r137_value, [$(32)])
    tl.store($(candidate_vmul_23_ptr) + r137_z, r137_value)
  }

def candidate138 : ComputeKernel :=
  let candidate_vmul_23_ptr : RegionName := "candidate_vmul_23"
  let candidate_vneg_20_ptr : RegionName := "candidate_vneg_20"
  triton {
    r138_z = tl.arange($(32))
    r138_value = -tl.load($(candidate_vmul_23_ptr) + r138_z, dtype=tl.float32)
    r138_value = r138_value.to(tl.float32)
    r138_value = tl.broadcast_to(r138_value, [$(32)])
    tl.store($(candidate_vneg_20_ptr) + r138_z, r138_value)
  }

def candidate139 : ComputeKernel :=
  let candidate_vneg_20_ptr : RegionName := "candidate_vneg_20"
  let candidate_vneg_21_ptr : RegionName := "candidate_vneg_21"
  triton {
    r139_z = tl.arange($(32))
    r139_value = -tl.load($(candidate_vneg_20_ptr) + r139_z, dtype=tl.float32)
    r139_value = r139_value.to(tl.float32)
    r139_value = tl.broadcast_to(r139_value, [$(32)])
    tl.store($(candidate_vneg_21_ptr) + r139_z, r139_value)
  }

def candidate140 : ComputeKernel :=
  let candidate_vto_copy_18_ptr : RegionName := "candidate_vto_copy_18"
  let candidate_vmax_8_value_ptr : RegionName := "candidate_vmax_8_value"
  let candidate_vsub_27_ptr : RegionName := "candidate_vsub_27"
  triton {
    r140_z = tl.arange($(32768))
    r140_value = (tl.load($(candidate_vto_copy_18_ptr) + ((((r140_z / $(1024)) % $(32)) * $(1024)) + (r140_z % $(1024))), dtype=tl.float32) - tl.load($(candidate_vmax_8_value_ptr) + ((r140_z / $(1024)) % $(32)), dtype=tl.float32))
    r140_value = r140_value.to(tl.float32)
    r140_value = tl.broadcast_to(r140_value, [$(32768)])
    tl.store($(candidate_vsub_27_ptr) + r140_z, r140_value)
  }

def candidate141 : ComputeKernel :=
  let candidate_vsub_27_ptr : RegionName := "candidate_vsub_27"
  let candidate_vexp_11_ptr : RegionName := "candidate_vexp_11"
  triton {
    r141_z = tl.arange($(32768))
    r141_value = tl.exp(tl.load($(candidate_vsub_27_ptr) + ((((r141_z / $(1024)) % $(32)) * $(1024)) + (r141_z % $(1024))), dtype=tl.float32))
    r141_value = r141_value.to(tl.float32)
    r141_value = tl.broadcast_to(r141_value, [$(32768)])
    tl.store($(candidate_vexp_11_ptr) + r141_z, r141_value)
  }

def candidate142 : ComputeKernel :=
  let candidate_vsum_19_ptr : RegionName := "candidate_vsum_19"
  let candidate_vneg_21_ptr : RegionName := "candidate_vneg_21"
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  triton {
    r142_z = tl.arange($(32))
    r142_value = (tl.load($(candidate_vneg_21_ptr) + r142_z, dtype=tl.float32) / tl.load($(candidate_vsum_19_ptr) + r142_z, dtype=tl.float32))
    r142_value = r142_value.to(tl.float32)
    r142_value = tl.broadcast_to(r142_value, [$(32)])
    tl.store($(candidate_vdiv_3_ptr) + r142_z, r142_value)
  }

def candidate143 : ComputeKernel :=
  let candidate_vexp_11_ptr : RegionName := "candidate_vexp_11"
  let candidate_vdiv_3_ptr : RegionName := "candidate_vdiv_3"
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  triton {
    r143_z = tl.arange($(32768))
    r143_value = (tl.load($(candidate_vdiv_3_ptr) + ((r143_z / $(1024)) % $(32)), dtype=tl.float32) * tl.load($(candidate_vexp_11_ptr) + ((((r143_z / $(1024)) % $(32)) * $(1024)) + (r143_z % $(1024))), dtype=tl.float32))
    r143_value = r143_value.to(tl.float32)
    r143_value = tl.broadcast_to(r143_value, [$(32768)])
    tl.store($(candidate_vmul_24_ptr) + r143_z, r143_value)
  }

def candidate144 : ComputeKernel :=
  let candidate_vmul_24_ptr : RegionName := "candidate_vmul_24"
  let candidate_vneg_22_ptr : RegionName := "candidate_vneg_22"
  triton {
    r144_z = tl.arange($(32768))
    r144_value = -tl.load($(candidate_vmul_24_ptr) + ((((r144_z / $(1024)) % $(32)) * $(1024)) + (r144_z % $(1024))), dtype=tl.float32)
    r144_value = r144_value.to(tl.float32)
    r144_value = tl.broadcast_to(r144_value, [$(32768)])
    tl.store($(candidate_vneg_22_ptr) + r144_z, r144_value)
  }

def candidate145 : ComputeKernel :=
  let candidate_vneg_22_ptr : RegionName := "candidate_vneg_22"
  let candidate_vsum_21_ptr : RegionName := "candidate_vsum_21"
  triton {
    r145_z = tl.arange($(32))
    r145_lane = tl.arange($(1024))
    r145_value = tl.sum(tl.load($(candidate_vneg_22_ptr) + ((r145_z[:, None] * $(1024)) + r145_lane[None, :]), dtype=tl.float32), axis=1)
    r145_value = r145_value.to(tl.float32)
    r145_value = tl.broadcast_to(r145_value, [$(32)])
    tl.store($(candidate_vsum_21_ptr) + r145_z, r145_value)
  }

def candidate146 : ComputeKernel :=
  let candidate_vneg_21_ptr : RegionName := "candidate_vneg_21"
  let candidate_vsum_21_ptr : RegionName := "candidate_vsum_21"
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  triton {
    r146_z = tl.arange($(32))
    r146_value = (tl.load($(candidate_vneg_21_ptr) + r146_z, dtype=tl.float32) + tl.load($(candidate_vsum_21_ptr) + r146_z, dtype=tl.float32))
    r146_value = r146_value.to(tl.float32)
    r146_value = tl.broadcast_to(r146_value, [$(32)])
    tl.store($(candidate_vadd_22_ptr) + r146_z, r146_value)
  }

def candidate147 : ComputeKernel :=
  let candidate_vneg_22_ptr : RegionName := "candidate_vneg_22"
  let candidate_vneg_23_ptr : RegionName := "candidate_vneg_23"
  triton {
    r147_z = tl.arange($(32768))
    r147_value = -tl.load($(candidate_vneg_22_ptr) + ((((r147_z / $(1024)) % $(32)) * $(1024)) + (r147_z % $(1024))), dtype=tl.float32)
    r147_value = r147_value.to(tl.float32)
    r147_value = tl.broadcast_to(r147_value, [$(32768)])
    tl.store($(candidate_vneg_23_ptr) + r147_z, r147_value)
  }

def candidate148 : ComputeKernel :=
  let candidate_vneg_20_ptr : RegionName := "candidate_vneg_20"
  let candidate_vscatter_add_3_ptr : RegionName := "candidate_vscatter_add_3"
  triton {
    r148_z = tl.arange($(32))
    r148_value = tl.broadcast_to(0.0, [$(32)])
    for r148_lane in range($(1)) {
      r148_value = tl.where(tl.full([], $(0), dtype=tl.int64) == tl.cast($(0), tl.int64), (r148_value + tl.load($(candidate_vneg_20_ptr) + ((r148_z + r148_lane) % $(32)), dtype=tl.float32)), r148_value)
    }
    r148_value = r148_value.to(tl.float32)
    r148_value = tl.broadcast_to(r148_value, [$(32)])
    tl.store($(candidate_vscatter_add_3_ptr) + r148_z, r148_value)
  }

def candidate149 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vneg_23_ptr : RegionName := "candidate_vneg_23"
  let candidate_vgather_14_ptr : RegionName := "candidate_vgather_14"
  triton {
    r149_z = tl.arange($(32))
    r149_value = tl.load($(candidate_vneg_23_ptr) + ((r149_z * $(1024)) + (tl.load($(parameter1_ptr) + (r149_z + $(288)), dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r149_value = r149_value.to(tl.float32)
    r149_value = tl.broadcast_to(r149_value, [$(32)])
    tl.store($(candidate_vgather_14_ptr) + r149_z, r149_value)
  }

def candidate150 : ComputeKernel :=
  let candidate_vscatter_add_3_ptr : RegionName := "candidate_vscatter_add_3"
  let candidate_vgather_14_ptr : RegionName := "candidate_vgather_14"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  triton {
    r150_z = tl.arange($(32))
    r150_value = (tl.load($(candidate_vscatter_add_3_ptr) + r150_z, dtype=tl.float32) + tl.load($(candidate_vgather_14_ptr) + r150_z, dtype=tl.float32))
    r150_value = r150_value.to(tl.float32)
    r150_value = tl.broadcast_to(r150_value, [$(32)])
    tl.store($(candidate_vadd_23_ptr) + r150_z, r150_value)
  }

def candidate151 : ComputeKernel :=
  let candidate_vneg_23_ptr : RegionName := "candidate_vneg_23"
  let candidate_vadd_24_ptr : RegionName := "candidate_vadd_24"
  triton {
    r151_z = tl.arange($(32768))
    r151_value = (tl.load($(candidate_vneg_23_ptr) + ((((r151_z / $(1024)) % $(32)) * $(1024)) + (r151_z % $(1024))), dtype=tl.float32) + 0.0)
    r151_value = r151_value.to(tl.float32)
    r151_value = tl.broadcast_to(r151_value, [$(32768)])
    tl.store($(candidate_vadd_24_ptr) + r151_z, r151_value)
  }

def candidate152 : ComputeKernel :=
  let parameter1_ptr : RegionName := "parameter1"
  let candidate_vadd_23_ptr : RegionName := "candidate_vadd_23"
  let candidate_vadd_24_ptr : RegionName := "candidate_vadd_24"
  let candidate_vscatter_6_ptr : RegionName := "candidate_vscatter_6"
  triton {
    r152_z = tl.arange($(32768))
    r152_value = tl.broadcast_to(tl.load($(candidate_vadd_24_ptr) + ((((r152_z / $(1024)) % $(32)) * $(1024)) + (r152_z % $(1024))), dtype=tl.float32), [$(32768)])
    for r152_lane in range($(1)) {
      r152_value = tl.where(tl.load($(parameter1_ptr) + (((((r152_z / $(1024)) % $(32)) + r152_lane) % $(32)) + $(288)), dtype=tl.int64) == tl.cast((r152_z % $(1024)), tl.int64), tl.load($(candidate_vadd_23_ptr) + ((r152_z / $(1024)) % $(32)), dtype=tl.float32), r152_value)
    }
    r152_value = r152_value.to(tl.float32)
    r152_value = tl.broadcast_to(r152_value, [$(32768)])
    tl.store($(candidate_vscatter_6_ptr) + r152_z, r152_value)
  }

def candidate153 : ComputeKernel :=
  let candidate_vmax_8_index_ptr : RegionName := "candidate_vmax_8_index"
  let candidate_vscatter_6_ptr : RegionName := "candidate_vscatter_6"
  let candidate_vgather_15_ptr : RegionName := "candidate_vgather_15"
  triton {
    r153_z = tl.arange($(32))
    r153_value = tl.load($(candidate_vscatter_6_ptr) + ((r153_z * $(1024)) + (tl.load($(candidate_vmax_8_index_ptr) + r153_z, dtype=tl.int64) % $(1024))), dtype=tl.float32)
    r153_value = r153_value.to(tl.float32)
    r153_value = tl.broadcast_to(r153_value, [$(32)])
    tl.store($(candidate_vgather_15_ptr) + r153_z, r153_value)
  }

def candidate154 : ComputeKernel :=
  let candidate_vadd_22_ptr : RegionName := "candidate_vadd_22"
  let candidate_vgather_15_ptr : RegionName := "candidate_vgather_15"
  let candidate_vadd_25_ptr : RegionName := "candidate_vadd_25"
  triton {
    r154_z = tl.arange($(32))
    r154_value = (tl.load($(candidate_vgather_15_ptr) + r154_z, dtype=tl.float32) + tl.load($(candidate_vadd_22_ptr) + r154_z, dtype=tl.float32))
    r154_value = r154_value.to(tl.float32)
    r154_value = tl.broadcast_to(r154_value, [$(32)])
    tl.store($(candidate_vadd_25_ptr) + r154_z, r154_value)
  }

def candidate155 : ComputeKernel :=
  let candidate_vscatter_6_ptr : RegionName := "candidate_vscatter_6"
  let candidate_vadd_26_ptr : RegionName := "candidate_vadd_26"
  triton {
    r155_z = tl.arange($(32768))
    r155_value = (tl.load($(candidate_vscatter_6_ptr) + ((((r155_z / $(1024)) % $(32)) * $(1024)) + (r155_z % $(1024))), dtype=tl.float32) + 0.0)
    r155_value = r155_value.to(tl.float32)
    r155_value = tl.broadcast_to(r155_value, [$(32768)])
    tl.store($(candidate_vadd_26_ptr) + r155_z, r155_value)
  }

def candidate156 : ComputeKernel :=
  let candidate_vmax_8_index_ptr : RegionName := "candidate_vmax_8_index"
  let candidate_vadd_25_ptr : RegionName := "candidate_vadd_25"
  let candidate_vadd_26_ptr : RegionName := "candidate_vadd_26"
  let candidate_vscatter_7_ptr : RegionName := "candidate_vscatter_7"
  triton {
    r156_z = tl.arange($(32768))
    r156_value = tl.broadcast_to(tl.load($(candidate_vadd_26_ptr) + ((((r156_z / $(1024)) % $(32)) * $(1024)) + (r156_z % $(1024))), dtype=tl.float32), [$(32768)])
    for r156_lane in range($(1)) {
      r156_value = tl.where(tl.load($(candidate_vmax_8_index_ptr) + ((r156_z / $(1024)) % $(32)), dtype=tl.int64) == tl.cast((r156_z % $(1024)), tl.int64), tl.load($(candidate_vadd_25_ptr) + ((r156_z / $(1024)) % $(32)), dtype=tl.float32), r156_value)
    }
    r156_value = r156_value.to(tl.float32)
    r156_value = tl.broadcast_to(r156_value, [$(32768)])
    tl.store($(candidate_vscatter_7_ptr) + r156_z, r156_value)
  }

def candidate157 : ComputeKernel :=
  let candidate_vscatter_7_ptr : RegionName := "candidate_vscatter_7"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  triton {
    r157_z = tl.arange($(32768))
    r157_value = tl.load($(candidate_vscatter_7_ptr) + ((((r157_z / $(1024)) % $(32)) * $(1024)) + (r157_z % $(1024))), dtype=tl.float32)
    r157_value = r157_value.to(tl.bfloat16)
    r157_value = tl.broadcast_to(r157_value, [$(32768)])
    tl.store($(candidate_vto_copy_19_ptr) + r157_z, r157_value)
  }

def candidate158 : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_19_ptr : RegionName := "candidate_vto_copy_19"
  let candidate_vmm_14_ptr : RegionName := "candidate_vmm_14"
  triton {
    r158_row = tl.arange($(32))
    r158_col = tl.arange($(64))
    r158_lane = tl.arange($(1024))
    r158_left = tl.load($(candidate_vto_copy_19_ptr) + (((r158_row[:, None] % $(32)) * $(1024)) + (r158_lane[None, :] % $(1024))), dtype=tl.bfloat16)
    r158_right = tl.load($(candidate_vmul_ptr) + (((r158_lane[:, None] % $(1024)) * $(64)) + (r158_col[None, :] % $(64))), dtype=tl.bfloat16)
    r158_value = tl.dot(r158_left, r158_right)
    r158_value = r158_value.to(tl.bfloat16)
    tl.store($(candidate_vmm_14_ptr) + ((r158_row[:, None] * $(64)) + r158_col[None, :]), r158_value)
  }

def candidate159 : ComputeKernel :=
  let candidate_vslice_scatter_2_ptr : RegionName := "candidate_vslice_scatter_2"
  let candidate_vmm_14_ptr : RegionName := "candidate_vmm_14"
  let candidate_vslice_scatter_3_ptr : RegionName := "candidate_vslice_scatter_3"
  triton {
    r159_z = tl.arange($(20480))
    r159_value = tl.where(((((r159_z / $(64)) % $(320)) >= $(288)) & (((r159_z / $(64)) % $(320)) < $(320)) & ((((r159_z / $(64)) % $(320)) - $(288)) % $(1) == $(0))), tl.load($(candidate_vmm_14_ptr) + ((((((r159_z / $(64)) % $(320)) - $(288)) % $(32)) * $(64)) + (r159_z % $(64))), dtype=tl.bfloat16), tl.load($(candidate_vslice_scatter_2_ptr) + ((((r159_z / $(64)) % $(320)) * $(64)) + (r159_z % $(64))), dtype=tl.bfloat16))
    r159_value = r159_value.to(tl.bfloat16)
    r159_value = tl.broadcast_to(r159_value, [$(20480)])
    tl.store($(candidate_vslice_scatter_3_ptr) + r159_z, r159_value)
  }

def candidate160 : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vslice_scatter_3_ptr : RegionName := "candidate_vslice_scatter_3"
  triton {
    z = tl.arange($(20480))
    value = tl.load($(candidate_vslice_scatter_3_ptr) + ((((z / $(64)) % $(320)) * $(64)) + (z % $(64))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(20480)])
    tl.store($(out_ptr) + z, value)
  }

theorem candidate_source : VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_dx.Kernels.candidate.surfaceBody =
    candidate0.surfaceBody ++
    candidate1.surfaceBody ++
    candidate2.surfaceBody ++
    candidate3.surfaceBody ++
    candidate4.surfaceBody ++
    candidate5.surfaceBody ++
    candidate6.surfaceBody ++
    candidate7.surfaceBody ++
    candidate8.surfaceBody ++
    candidate9.surfaceBody ++
    candidate10.surfaceBody ++
    candidate11.surfaceBody ++
    candidate12.surfaceBody ++
    candidate13.surfaceBody ++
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
    candidate31.surfaceBody ++
    candidate32.surfaceBody ++
    candidate33.surfaceBody ++
    candidate34.surfaceBody ++
    candidate35.surfaceBody ++
    candidate36.surfaceBody ++
    candidate37.surfaceBody ++
    candidate38.surfaceBody ++
    candidate39.surfaceBody ++
    candidate40.surfaceBody ++
    candidate41.surfaceBody ++
    candidate42.surfaceBody ++
    candidate43.surfaceBody ++
    candidate44.surfaceBody ++
    candidate45.surfaceBody ++
    candidate46.surfaceBody ++
    candidate47.surfaceBody ++
    candidate48.surfaceBody ++
    candidate49.surfaceBody ++
    candidate50.surfaceBody ++
    candidate51.surfaceBody ++
    candidate52.surfaceBody ++
    candidate53.surfaceBody ++
    candidate54.surfaceBody ++
    candidate55.surfaceBody ++
    candidate56.surfaceBody ++
    candidate57.surfaceBody ++
    candidate58.surfaceBody ++
    candidate59.surfaceBody ++
    candidate60.surfaceBody ++
    candidate61.surfaceBody ++
    candidate62.surfaceBody ++
    candidate63.surfaceBody ++
    candidate64.surfaceBody ++
    candidate65.surfaceBody ++
    candidate66.surfaceBody ++
    candidate67.surfaceBody ++
    candidate68.surfaceBody ++
    candidate69.surfaceBody ++
    candidate70.surfaceBody ++
    candidate71.surfaceBody ++
    candidate72.surfaceBody ++
    candidate73.surfaceBody ++
    candidate74.surfaceBody ++
    candidate75.surfaceBody ++
    candidate76.surfaceBody ++
    candidate77.surfaceBody ++
    candidate78.surfaceBody ++
    candidate79.surfaceBody ++
    candidate80.surfaceBody ++
    candidate81.surfaceBody ++
    candidate82.surfaceBody ++
    candidate83.surfaceBody ++
    candidate84.surfaceBody ++
    candidate85.surfaceBody ++
    candidate86.surfaceBody ++
    candidate87.surfaceBody ++
    candidate88.surfaceBody ++
    candidate89.surfaceBody ++
    candidate90.surfaceBody ++
    candidate91.surfaceBody ++
    candidate92.surfaceBody ++
    candidate93.surfaceBody ++
    candidate94.surfaceBody ++
    candidate95.surfaceBody ++
    candidate96.surfaceBody ++
    candidate97.surfaceBody ++
    candidate98.surfaceBody ++
    candidate99.surfaceBody ++
    candidate100.surfaceBody ++
    candidate101.surfaceBody ++
    candidate102.surfaceBody ++
    candidate103.surfaceBody ++
    candidate104.surfaceBody ++
    candidate105.surfaceBody ++
    candidate106.surfaceBody ++
    candidate107.surfaceBody ++
    candidate108.surfaceBody ++
    candidate109.surfaceBody ++
    candidate110.surfaceBody ++
    candidate111.surfaceBody ++
    candidate112.surfaceBody ++
    candidate113.surfaceBody ++
    candidate114.surfaceBody ++
    candidate115.surfaceBody ++
    candidate116.surfaceBody ++
    candidate117.surfaceBody ++
    candidate118.surfaceBody ++
    candidate119.surfaceBody ++
    candidate120.surfaceBody ++
    candidate121.surfaceBody ++
    candidate122.surfaceBody ++
    candidate123.surfaceBody ++
    candidate124.surfaceBody ++
    candidate125.surfaceBody ++
    candidate126.surfaceBody ++
    candidate127.surfaceBody ++
    candidate128.surfaceBody ++
    candidate129.surfaceBody ++
    candidate130.surfaceBody ++
    candidate131.surfaceBody ++
    candidate132.surfaceBody ++
    candidate133.surfaceBody ++
    candidate134.surfaceBody ++
    candidate135.surfaceBody ++
    candidate136.surfaceBody ++
    candidate137.surfaceBody ++
    candidate138.surfaceBody ++
    candidate139.surfaceBody ++
    candidate140.surfaceBody ++
    candidate141.surfaceBody ++
    candidate142.surfaceBody ++
    candidate143.surfaceBody ++
    candidate144.surfaceBody ++
    candidate145.surfaceBody ++
    candidate146.surfaceBody ++
    candidate147.surfaceBody ++
    candidate148.surfaceBody ++
    candidate149.surfaceBody ++
    candidate150.surfaceBody ++
    candidate151.surfaceBody ++
    candidate152.surfaceBody ++
    candidate153.surfaceBody ++
    candidate154.surfaceBody ++
    candidate155.surfaceBody ++
    candidate156.surfaceBody ++
    candidate157.surfaceBody ++
    candidate158.surfaceBody ++
    candidate159.surfaceBody ++
    candidate160.surfaceBody := rfl

#axiomsClean candidate_source
end
end VeriTile.Triton.FP.ChunkedLM.DX
