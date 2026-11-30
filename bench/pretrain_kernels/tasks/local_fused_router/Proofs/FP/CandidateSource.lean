import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.ExactSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section

def fusedScratch : Scratch :=
  {plainScratch Bool.true with
    nan := "literal_nan"
    isnan := "visnan"
    clean := "candidate_vsigmoid"
    weighted := "candidate_vmul"}

def fusedSigmoid (scratch : Scratch) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  triton {
    r0_z = tl.arange($(32768))
    r0_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r0_z / $(128)) % $(256)) * $(128)) + (r0_z % $(128))), dtype=tl.float32))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(32768)])
    tl.store($(vsigmoid_ptr) + r0_z, r0_value)
  }

def fusedSortedValue (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_value_ptr : RegionName := scratch.sortedValue
  triton {
    r1_z = tl.arange($(32768))
    r1_lane = tl.arange($(128))
    r1_row_values = tl.load($(vwhere_ptr) + ((((r1_z[:, None] / $(128)) % $(256)) * $(128)) + (r1_lane[None, :] % $(128))), dtype=tl.float32)
    r1_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r1_other in range($(128)) {
      r1_other_value = tl.load($(vwhere_ptr) + ((((r1_z[:, None] / $(128)) % $(256)) * $(128)) + (r1_other % $(128))), dtype=tl.float32)
      r1_other_nan = r1_other_value != r1_other_value
      r1_row_nan = r1_row_values != r1_row_values
      r1_strict = (r1_other_nan & (~r1_row_nan)) | (((~r1_other_nan) & (~r1_row_nan)) & (r1_other_value > r1_row_values))
      r1_equal = (r1_other_nan & r1_row_nan) | (r1_other_value == r1_row_values)
      r1_rank = r1_rank + tl.where(r1_strict | (r1_equal & (r1_other < r1_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r1_selected = r1_rank == tl.cast((r1_z % $(128))[:, None], tl.int64)
    r1_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r1_cutoff in range($(128)) {
      r1_value = r1_value + tl.cast(tl.sum(r1_selected & (r1_lane[None, :] > r1_cutoff), axis=1), tl.int64)
    }
    r1_value = tl.load($(vwhere_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (tl.cast(r1_value, tl.uint32) % $(128))), dtype=tl.float32)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(32768)])
    tl.store($(vsort_value_ptr) + r1_z, r1_value)
  }

def fusedSortedIndex (scratch : Scratch) : ComputeKernel :=
  let vwhere_ptr : RegionName := scratch.clean
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  triton {
    r2_z = tl.arange($(32768))
    r2_lane = tl.arange($(128))
    r2_row_values = tl.load($(vwhere_ptr) + ((((r2_z[:, None] / $(128)) % $(256)) * $(128)) + (r2_lane[None, :] % $(128))), dtype=tl.float32)
    r2_rank = tl.full([$(32768), $(128)], $(0), dtype=tl.int64)
    for r2_other in range($(128)) {
      r2_other_value = tl.load($(vwhere_ptr) + ((((r2_z[:, None] / $(128)) % $(256)) * $(128)) + (r2_other % $(128))), dtype=tl.float32)
      r2_other_nan = r2_other_value != r2_other_value
      r2_row_nan = r2_row_values != r2_row_values
      r2_strict = (r2_other_nan & (~r2_row_nan)) | (((~r2_other_nan) & (~r2_row_nan)) & (r2_other_value > r2_row_values))
      r2_equal = (r2_other_nan & r2_row_nan) | (r2_other_value == r2_row_values)
      r2_rank = r2_rank + tl.where(r2_strict | (r2_equal & (r2_other < r2_lane[None, :])), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    }
    r2_selected = r2_rank == tl.cast((r2_z % $(128))[:, None], tl.int64)
    r2_value = tl.full([$(32768)], $(0), dtype=tl.int64)
    for r2_cutoff in range($(128)) {
      r2_value = r2_value + tl.cast(tl.sum(r2_selected & (r2_lane[None, :] > r2_cutoff), axis=1), tl.int64)
    }
    r2_value = tl.broadcast_to(r2_value, [$(32768)])
    tl.store($(vsort_index_ptr) + r2_z, r2_value)
  }

def fusedGathered (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vgather_ptr : RegionName := scratch.gathered
  triton {
    r3_z = tl.arange($(1536))
    r3_value = tl.load($(vsigmoid_ptr) + ((((r3_z / $(6)) % $(256)) * $(128)) + (tl.load($(vsort_index_ptr) + ((((r3_z / $(6)) % $(256)) * $(128)) + (r3_z % $(6))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(1536)])
    tl.store($(vgather_ptr) + r3_z, r3_value)
  }

def fusedTotal (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vsum_1_ptr : RegionName := scratch.total
  triton {
    r4_z = tl.arange($(256))
    r4_lane = tl.arange($(6))
    r4_value = tl.sum(tl.load($(vgather_ptr) + ((r4_z[:, None] * $(6)) + r4_lane[None, :]), dtype=tl.float32), axis=1)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(256)])
    tl.store($(vsum_1_ptr) + r4_z, r4_value)
  }

def fusedGuardedTotal (scratch : Scratch) : ComputeKernel :=
  let vsum_1_ptr : RegionName := scratch.total
  let vadd_ptr : RegionName := scratch.guardedTotal
  triton {
    r5_z = tl.arange($(256))
    r5_value = (tl.load($(vsum_1_ptr) + r5_z, dtype=tl.float32) + 0.00000000000000000001)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(256)])
    tl.store($(vadd_ptr) + r5_z, r5_value)
  }

def fusedNormalized (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vadd_ptr : RegionName := scratch.guardedTotal
  let vdiv_ptr : RegionName := scratch.normalized
  triton {
    r6_z = tl.arange($(1536))
    r6_value = (tl.load($(vgather_ptr) + ((((r6_z / $(6)) % $(256)) * $(6)) + (r6_z % $(6))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r6_z / $(6)) % $(256)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(1536)])
    tl.store($(vdiv_ptr) + r6_z, r6_value)
  }

def fusedWeighted (scratch : Scratch) : ComputeKernel :=
  let vdiv_ptr : RegionName := scratch.normalized
  let vmul_1_ptr : RegionName := scratch.weighted
  triton {
    r7_z = tl.arange($(1536))
    r7_value = (tl.load($(vdiv_ptr) + ((((r7_z / $(6)) % $(256)) * $(6)) + (r7_z % $(6))), dtype=tl.float32) * 2.826)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(1536)])
    tl.store($(vmul_1_ptr) + r7_z, r7_value)
  }

def fusedScattered (scratch : Scratch) : ComputeKernel :=
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vmul_1_ptr : RegionName := scratch.weighted
  let vscatter_ptr : RegionName := scratch.scattered
  triton {
    r8_z = tl.arange($(32768))
    r8_value = tl.broadcast_to(0.0, [$(32768)])
    for r8_lane in range($(6)) {
      r8_value = tl.where(tl.load($(vsort_index_ptr) + ((((r8_z / $(128)) % $(256)) * $(128)) + (r8_lane % $(128))), dtype=tl.int64) == tl.cast((r8_z % $(128)), tl.int64), tl.load($(vmul_1_ptr) + ((((r8_z / $(128)) % $(256)) * $(6)) + (r8_lane % $(6))), dtype=tl.float32), r8_value)
    }
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(32768)])
    tl.store($(vscatter_ptr) + r8_z, r8_value)
  }

def fusedOutput (scratch : Scratch) : ComputeKernel :=
  let vscatter_ptr : RegionName := scratch.scattered
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(32768))
    value = tl.load($(vscatter_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(32768)])
    tl.store($(out_ptr) + z, value)
  }

theorem fusedStage0_exact : fusedSigmoid fusedScratch = FusedRoute.Exact.candidate0 := rfl
#axiomsClean fusedStage0_exact

theorem fusedStage1_exact : fusedSortedValue fusedScratch = FusedRoute.Exact.candidate1 := rfl
#axiomsClean fusedStage1_exact

theorem fusedStage2_exact : fusedSortedIndex fusedScratch = FusedRoute.Exact.candidate2 := rfl
#axiomsClean fusedStage2_exact

theorem fusedStage3_exact : fusedGathered fusedScratch = FusedRoute.Exact.candidate3 := rfl
#axiomsClean fusedStage3_exact

theorem fusedStage4_exact : fusedTotal fusedScratch = FusedRoute.Exact.candidate4 := rfl
#axiomsClean fusedStage4_exact

theorem fusedStage5_exact : fusedGuardedTotal fusedScratch = FusedRoute.Exact.candidate5 := rfl
#axiomsClean fusedStage5_exact

theorem fusedStage6_exact : fusedNormalized fusedScratch = FusedRoute.Exact.candidate6 := rfl
#axiomsClean fusedStage6_exact

theorem fusedStage7_exact : fusedWeighted fusedScratch = FusedRoute.Exact.candidate7 := rfl
#axiomsClean fusedStage7_exact

theorem fusedStage8_exact : fusedScattered fusedScratch = FusedRoute.Exact.candidate8 := rfl
#axiomsClean fusedStage8_exact

theorem fusedStage9_exact : fusedOutput fusedScratch = FusedRoute.Exact.candidate9 := rfl
#axiomsClean fusedStage9_exact

end
end VeriTile.Triton.FP.RouterScratch
