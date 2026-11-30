import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Model
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.Trace
import bench.support.FP.DenseTile

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open StageSources
open VeriTile.Triton.FP.PermutePair (Word store32)
noncomputable section
set_option maxRecDepth 14000

abbrev model := VeriTile.Triton.FP.MaskedSeqAuxBackward.arithmeticModel

theorem comparison_ready (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).compareEq p .real = some (fun x y => FP.eq .ieeeValue x.f32 y.f32) := rfl

def original0 : ComputeKernel :=
  let literal_nan_ptr : RegionName := "literal_nan"
  triton {
    r0_z = tl.arange($(1))
    r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
    tl.store($(literal_nan_ptr) + r0_z, r0_value)
  }
theorem original0_source : originalStages[0]! = original0.surfaceBody := rfl

def original1 : ComputeKernel :=
  let constantf1ebabb642_ptr : RegionName := "constantf1ebabb642"
  let vge_ptr : RegionName := "vge"
  triton {
    r1_z = tl.arange($(32))
    r1_value = (tl.cast((r1_z % $(8)), tl.int64) >= tl.load($(constantf1ebabb642_ptr) + ((r1_z / $(8)) % $(4)), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(32)])
    tl.store($(vge_ptr) + r1_z, r1_value)
  }
theorem original1_source : originalStages[1]! = original1.surfaceBody := rfl

def original2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r2_z = tl.arange($(512))
    r2_value = tl.load($(input0_ptr) + ((((r2_z / $(16)) % $(32)) * $(16)) + (r2_z % $(16))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(vto_copy_ptr) + r2_z, r2_value)
  }
theorem original2_source : originalStages[2]! = original2.surfaceBody := rfl

def original3 : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsigmoid_ptr : RegionName := "vsigmoid"
  triton {
    r3_z = tl.arange($(512))
    r3_value = tl.sigmoid(tl.load($(vto_copy_ptr) + ((((r3_z / $(16)) % $(32)) * $(16)) + (r3_z % $(16))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(vsigmoid_ptr) + r3_z, r3_value)
  }
theorem original3_source : originalStages[3]! = original3.surfaceBody := rfl

def original4 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r4_z = tl.arange($(32))
    r4_lane = tl.arange($(16))
    r4_value = tl.sum(tl.load($(vsigmoid_ptr) + ((r4_z[:, None] * $(16)) + r4_lane[None, :]), dtype=tl.float32), axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(32)])
    tl.store($(vsum_1_ptr) + r4_z, r4_value)
  }
theorem original4_source : originalStages[4]! = original4.surfaceBody := rfl

def original5 : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r5_z = tl.arange($(32))
    r5_value = (tl.load($(vsum_1_ptr) + r5_z, dtype=tl.float32) + 0.00000000000000000001)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(32)])
    tl.store($(vadd_ptr) + r5_z, r5_value)
  }
theorem original5_source : originalStages[5]! = original5.surfaceBody := rfl

def original6 : ComputeKernel :=
  let vsigmoid_ptr : RegionName := "vsigmoid"
  let vadd_ptr : RegionName := "vadd"
  let vdiv_ptr : RegionName := "vdiv"
  triton {
    r6_z = tl.arange($(512))
    r6_value = (tl.load($(vsigmoid_ptr) + ((((r6_z / $(16)) % $(32)) * $(16)) + (r6_z % $(16))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r6_z / $(16)) % $(32)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(vdiv_ptr) + r6_z, r6_value)
  }
theorem original6_source : originalStages[6]! = original6.surfaceBody := rfl

def original7 : ComputeKernel :=
  let vdiv_ptr : RegionName := "vdiv"
  let visnan_ptr : RegionName := "visnan"
  triton {
    r7_z = tl.arange($(512))
    r7_value = (tl.load($(vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32) != tl.load($(vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32))
    r7_value = tl.broadcast_to(r7_value, [$(512)])
    tl.store($(visnan_ptr) + r7_z, r7_value)
  }
theorem original7_source : originalStages[7]! = original7.surfaceBody := rfl

def original8 : ComputeKernel :=
  let literal_nan_ptr : RegionName := "literal_nan"
  let vdiv_ptr : RegionName := "vdiv"
  let visnan_ptr : RegionName := "visnan"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r8_z = tl.arange($(512))
    r8_value = tl.where(tl.load($(visnan_ptr) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.int1), tl.load($(literal_nan_ptr) + $(0), dtype=tl.float32), tl.load($(vdiv_ptr) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(vwhere_ptr) + r8_z, r8_value)
  }
theorem original8_source : originalStages[8]! = original8.surfaceBody := rfl

def candidate0 : ComputeKernel :=
  let candidate_literal_nan_ptr : RegionName := "candidate_literal_nan"
  triton {
    r0_z = tl.arange($(1))
    r0_value = tl.bitcast(tl.cast($(2143289344), tl.uint32), tl.float32)
    tl.store($(candidate_literal_nan_ptr) + r0_z, r0_value)
  }
theorem candidate0_source : candidateStages[0]! = candidate0.surfaceBody := rfl

def candidate1 : ComputeKernel :=
  let constantf1ebabb642_ptr : RegionName := "constantf1ebabb642"
  let candidate_vge_ptr : RegionName := "candidate_vge"
  triton {
    r1_z = tl.arange($(32))
    r1_value = (tl.cast((r1_z % $(8)), tl.int64) >= tl.load($(constantf1ebabb642_ptr) + ((r1_z / $(8)) % $(4)), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(32)])
    tl.store($(candidate_vge_ptr) + r1_z, r1_value)
  }
theorem candidate1_source : candidateStages[1]! = candidate1.surfaceBody := rfl

def candidate2 : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r2_z = tl.arange($(512))
    r2_value = tl.load($(input0_ptr) + ((((r2_z / $(16)) % $(32)) * $(16)) + (r2_z % $(16))), dtype=tl.bfloat16)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(512)])
    tl.store($(candidate_vto_copy_ptr) + r2_z, r2_value)
  }
theorem candidate2_source : candidateStages[2]! = candidate2.surfaceBody := rfl

def candidate3 : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  triton {
    r3_z = tl.arange($(512))
    r3_value = tl.sigmoid(tl.load($(candidate_vto_copy_ptr) + ((((r3_z / $(16)) % $(32)) * $(16)) + (r3_z % $(16))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(512)])
    tl.store($(candidate_vsigmoid_ptr) + r3_z, r3_value)
  }
theorem candidate3_source : candidateStages[3]! = candidate3.surfaceBody := rfl

def candidate4 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r4_z = tl.arange($(32))
    r4_lane = tl.arange($(16))
    r4_value = tl.sum(tl.load($(candidate_vsigmoid_ptr) + ((r4_z[:, None] * $(16)) + r4_lane[None, :]), dtype=tl.float32), axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(32)])
    tl.store($(candidate_vsum_1_ptr) + r4_z, r4_value)
  }
theorem candidate4_source : candidateStages[4]! = candidate4.surfaceBody := rfl

def candidate5 : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  triton {
    r5_z = tl.arange($(32))
    r5_value = (tl.load($(candidate_vsum_1_ptr) + r5_z, dtype=tl.float32) + 0.00000000000000000001)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(32)])
    tl.store($(candidate_vadd_ptr) + r5_z, r5_value)
  }
theorem candidate5_source : candidateStages[5]! = candidate5.surfaceBody := rfl

def candidate6 : ComputeKernel :=
  let candidate_vsigmoid_ptr : RegionName := "candidate_vsigmoid"
  let candidate_vadd_ptr : RegionName := "candidate_vadd"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  triton {
    r6_z = tl.arange($(512))
    r6_value = (tl.load($(candidate_vsigmoid_ptr) + ((((r6_z / $(16)) % $(32)) * $(16)) + (r6_z % $(16))), dtype=tl.float32) / tl.load($(candidate_vadd_ptr) + ((r6_z / $(16)) % $(32)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(512)])
    tl.store($(candidate_vdiv_ptr) + r6_z, r6_value)
  }
theorem candidate6_source : candidateStages[6]! = candidate6.surfaceBody := rfl

def candidate7 : ComputeKernel :=
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_visnan_ptr : RegionName := "candidate_visnan"
  triton {
    r7_z = tl.arange($(512))
    r7_value = (tl.load($(candidate_vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32) != tl.load($(candidate_vdiv_ptr) + ((((r7_z / $(16)) % $(32)) * $(16)) + (r7_z % $(16))), dtype=tl.float32))
    r7_value = tl.broadcast_to(r7_value, [$(512)])
    tl.store($(candidate_visnan_ptr) + r7_z, r7_value)
  }
theorem candidate7_source : candidateStages[7]! = candidate7.surfaceBody := rfl

def candidate8 : ComputeKernel :=
  let candidate_literal_nan_ptr : RegionName := "candidate_literal_nan"
  let candidate_vdiv_ptr : RegionName := "candidate_vdiv"
  let candidate_visnan_ptr : RegionName := "candidate_visnan"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r8_z = tl.arange($(512))
    r8_value = tl.where(tl.load($(candidate_visnan_ptr) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.int1), tl.load($(candidate_literal_nan_ptr) + $(0), dtype=tl.float32), tl.load($(candidate_vdiv_ptr) + ((((r8_z / $(16)) % $(32)) * $(16)) + (r8_z % $(16))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(512)])
    tl.store($(candidate_vwhere_ptr) + r8_z, r8_value)
  }
theorem candidate8_source : candidateStages[8]! = candidate8.surfaceBody := rfl

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
