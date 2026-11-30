import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def plainSigmoidWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vsigmoid_ptr) + r1_z, r1_value)
  }

theorem plainSigmoid_source (d : Scratch) :
    (plainSigmoid d).surfaceBody=(plainSigmoidWidth 32768 d).surfaceBody := rfl

def plainIsnanWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let visnan_ptr : RegionName := scratch.isnan
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(vsigmoid_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.float32) != tl.load($(vsigmoid_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.float32))
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(visnan_ptr) + r2_z, r2_value)
  }

theorem plainIsnan_source (d : Scratch) :
    (plainIsnan d).surfaceBody=(plainIsnanWidth 32768 d).surfaceBody := rfl

def plainCleanWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let visnan_ptr : RegionName := scratch.isnan
  let literal_nan_ptr : RegionName := scratch.nan
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vwhere_ptr : RegionName := scratch.clean
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where(tl.load($(visnan_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.int1), tl.load($(literal_nan_ptr) + $(0), dtype=tl.float32), tl.load($(vsigmoid_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.float32))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vwhere_ptr) + r3_z, r3_value)
  }

theorem plainClean_source (d : Scratch) :
    (plainClean d).surfaceBody=(plainCleanWidth 32768 d).surfaceBody := rfl

def plainGuardedTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsum_1_ptr : RegionName := scratch.total
  let vadd_ptr : RegionName := scratch.guardedTotal
  triton {
    r8_z = tl.arange($(n))
    r8_value = (tl.load($(vsum_1_ptr) + r8_z, dtype=tl.float32) + 0.00000000000000000001)
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vadd_ptr) + r8_z, r8_value)
  }

theorem plainGuardedTotal_source (d : Scratch) :
    (plainGuardedTotal d).surfaceBody=(plainGuardedTotalWidth 256 d).surfaceBody := rfl

def plainNormalizedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_ptr : RegionName := scratch.gathered
  let vadd_ptr : RegionName := scratch.guardedTotal
  let vdiv_ptr : RegionName := scratch.normalized
  triton {
    r9_z = tl.arange($(n))
    r9_value = (tl.load($(vgather_ptr) + ((((r9_z / $(6)) % $(256)) * $(6)) + (r9_z % $(6))), dtype=tl.float32) / tl.load($(vadd_ptr) + ((r9_z / $(6)) % $(256)), dtype=tl.float32))
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vdiv_ptr) + r9_z, r9_value)
  }

theorem plainNormalized_source (d : Scratch) :
    (plainNormalized d).surfaceBody=(plainNormalizedWidth 1536 d).surfaceBody := rfl

def plainWeightedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vdiv_ptr : RegionName := scratch.normalized
  let vmul_1_ptr : RegionName := scratch.weighted
  triton {
    r10_z = tl.arange($(n))
    r10_value = (tl.load($(vdiv_ptr) + ((((r10_z / $(6)) % $(256)) * $(6)) + (r10_z % $(6))), dtype=tl.float32) * 2.826)
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vmul_1_ptr) + r10_z, r10_value)
  }

theorem plainWeighted_source (d : Scratch) :
    (plainWeighted d).surfaceBody=(plainWeightedWidth 1536 d).surfaceBody := rfl

def plainOutputWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vscatter_ptr : RegionName := scratch.scattered
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vscatter_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem plainOutput_source (d : Scratch) :
    (plainOutput d).surfaceBody=(plainOutputWidth 32768 d).surfaceBody := rfl

def biasedSigmoidWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.sigmoid(tl.load($(input0_ptr) + ((((r1_z / $(128)) % $(256)) * $(128)) + (r1_z % $(128))), dtype=tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vsigmoid_ptr) + r1_z, r1_value)
  }

theorem biasedSigmoid_source (d : Scratch) :
    (biasedSigmoid d).surfaceBody=(biasedSigmoidWidth 32768 d).surfaceBody := rfl

def biasedExpertBiasWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vadd_ptr : RegionName := scratch.expertBias
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(vsigmoid_ptr) + ((((r2_z / $(128)) % $(256)) * $(128)) + (r2_z % $(128))), dtype=tl.float32) + (-0.2 + (r2_z % $(128)) * 0.003149606299212599))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vadd_ptr) + r2_z, r2_value)
  }

theorem biasedExpertBias_source (d : Scratch) :
    (biasedExpertBias d).surfaceBody=(biasedExpertBiasWidth 32768 d).surfaceBody := rfl

def biasedIsnanWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vadd_ptr : RegionName := scratch.expertBias
  let visnan_ptr : RegionName := scratch.isnan
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(vadd_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.float32) != tl.load($(vadd_ptr) + ((((r3_z / $(128)) % $(256)) * $(128)) + (r3_z % $(128))), dtype=tl.float32))
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(visnan_ptr) + r3_z, r3_value)
  }

theorem biasedIsnan_source (d : Scratch) :
    (biasedIsnan d).surfaceBody=(biasedIsnanWidth 32768 d).surfaceBody := rfl

def biasedCleanWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let visnan_ptr : RegionName := scratch.isnan
  let literal_nan_ptr : RegionName := scratch.nan
  let vadd_ptr : RegionName := scratch.expertBias
  let vwhere_ptr : RegionName := scratch.clean
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.where(tl.load($(visnan_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.int1), tl.load($(literal_nan_ptr) + $(0), dtype=tl.float32), tl.load($(vadd_ptr) + ((((r4_z / $(128)) % $(256)) * $(128)) + (r4_z % $(128))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vwhere_ptr) + r4_z, r4_value)
  }

theorem biasedClean_source (d : Scratch) :
    (biasedClean d).surfaceBody=(biasedCleanWidth 32768 d).surfaceBody := rfl

def biasedGuardedTotalWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsum_1_ptr : RegionName := scratch.total
  let vadd_1_ptr : RegionName := scratch.guardedTotal
  triton {
    r9_z = tl.arange($(n))
    r9_value = (tl.load($(vsum_1_ptr) + r9_z, dtype=tl.float32) + 0.00000000000000000001)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vadd_1_ptr) + r9_z, r9_value)
  }

theorem biasedGuardedTotal_source (d : Scratch) :
    (biasedGuardedTotal d).surfaceBody=(biasedGuardedTotalWidth 256 d).surfaceBody := rfl

def biasedNormalizedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vgather_1_ptr : RegionName := scratch.gathered
  let vadd_1_ptr : RegionName := scratch.guardedTotal
  let vdiv_ptr : RegionName := scratch.normalized
  triton {
    r10_z = tl.arange($(n))
    r10_value = (tl.load($(vgather_1_ptr) + ((((r10_z / $(6)) % $(256)) * $(6)) + (r10_z % $(6))), dtype=tl.float32) / tl.load($(vadd_1_ptr) + ((r10_z / $(6)) % $(256)), dtype=tl.float32))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vdiv_ptr) + r10_z, r10_value)
  }

theorem biasedNormalized_source (d : Scratch) :
    (biasedNormalized d).surfaceBody=(biasedNormalizedWidth 1536 d).surfaceBody := rfl

def biasedWeightedWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vdiv_ptr : RegionName := scratch.normalized
  let vmul_1_ptr : RegionName := scratch.weighted
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(vdiv_ptr) + ((((r11_z / $(6)) % $(256)) * $(6)) + (r11_z % $(6))), dtype=tl.float32) * 2.826)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vmul_1_ptr) + r11_z, r11_value)
  }

theorem biasedWeighted_source (d : Scratch) :
    (biasedWeighted d).surfaceBody=(biasedWeightedWidth 1536 d).surfaceBody := rfl

def biasedOutputWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vscatter_ptr : RegionName := scratch.scattered
  let out_ptr : RegionName := "out"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vscatter_ptr) + ((((z / $(128)) % $(256)) * $(128)) + (z % $(128))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

theorem biasedOutput_source (d : Scratch) :
    (biasedOutput d).surfaceBody=(biasedOutputWidth 32768 d).surfaceBody := rfl

end
end VeriTile.Triton.FP.RouterScratch
