import bench.pretrain_kernels.tasks.local_route.Proofs.FP.MapSource
import bench.pretrain_kernels.tasks.local_fused_router.Proofs.FP.CandidateSource
import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource
namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def fusedSigmoidWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r0_z / $(128)) % $(256)) * $(128)) + (r0_z % $(128))), dtype=tl.float32))
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vsigmoid_ptr) + r0_z, r0_value)
  }

theorem fusedSigmoid_source (d : Scratch) :
    (fusedSigmoid d).surfaceBody=(fusedSigmoidWidth 32768 d).surfaceBody := rfl

def fusedGuardedTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsum_1_ptr : RegionName := scratch.total
  let vadd_ptr : RegionName := scratch.guardedTotal
  triton {
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(vsum_1_ptr) + r5_z, dtype=tl.float32) + 0.00000000000000000001)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vadd_ptr) + r5_z, r5_value)
  }

theorem fusedGuardedTotal_source (d : Scratch) :
    (fusedGuardedTotal d).surfaceBody=(fusedGuardedTotalWidth 256 d).surfaceBody := rfl

def fusedNormalizedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vadd_ptr : RegionName := scratch.guardedTotal
  let vdiv_ptr : RegionName := scratch.normalized
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(vgather_ptr) + ((((r6_z / $(6)) % $(256)) * $(6)) + (r6_z % $(6))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r6_z / $(6)) % $(256)), dtype=tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vdiv_ptr) + r6_z, r6_value)
  }

theorem fusedNormalized_source (d : Scratch) :
    (fusedNormalized d).surfaceBody=(fusedNormalizedWidth 1536 d).surfaceBody := rfl

def fusedWeightedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vdiv_ptr : RegionName := scratch.normalized
  let vmul_1_ptr : RegionName := scratch.weighted
  triton {
    r7_z = tl.arange($(n))
    r7_value = (tl.load($(vdiv_ptr) + ((((r7_z / $(6)) % $(256)) * $(6)) + (r7_z % $(6))), dtype=tl.float32) * 2.826)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vmul_1_ptr) + r7_z, r7_value)
  }

theorem fusedWeighted_source (d : Scratch) :
    (fusedWeighted d).surfaceBody=(fusedWeightedWidth 1536 d).surfaceBody := rfl

def fusedOutputWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vscatter_ptr : RegionName := scratch.scattered
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vscatter_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem fusedOutput_source (d : Scratch) :
    (fusedOutput d).surfaceBody=(fusedOutputWidth 32768 d).surfaceBody := rfl


end
end VeriTile.Triton.FP.RouterScratch
