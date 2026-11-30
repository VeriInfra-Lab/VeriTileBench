import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchSource

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton
noncomputable section
set_option maxHeartbeats 5400000

def plainScatterWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vmul_1_ptr : RegionName := scratch.weighted
  let vscatter_ptr : RegionName := scratch.scattered
  triton {
    r11_z = tl.arange($(n))
    r11_value = tl.broadcast_to(0.0, [$(n)])
    for r11_lane in range($(6)) {
      r11_value = tl.where(tl.load($(vsort_index_ptr) + ((((r11_z / $(128)) % $(256)) * $(128)) + (r11_lane % $(128))), dtype=tl.int64) == tl.cast((r11_z % $(128)), tl.int64), tl.load($(vmul_1_ptr) + ((((r11_z / $(128)) % $(256)) * $(6)) + (r11_lane % $(6))), dtype=tl.float32), r11_value)
    }
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vscatter_ptr) + r11_z, r11_value)
  }

def plainScatterHead (n : Nat) (d : Scratch) := (plainScatterWidth n d).surfaceBody.take 2

def plainScatterLoop (n : Nat) (d : Scratch) :=
  match ((plainScatterWidth n d).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def plainScatterTail (n : Nat) (d : Scratch) := (plainScatterWidth n d).surfaceBody.drop 3

theorem plainScatter_code (d : Scratch) :
    (plainScattered d).surfaceBody=(plainScatterWidth 32768 d).surfaceBody := rfl

theorem plainScatter_split (n : Nat) (d : Scratch) :
    (plainScatterWidth n d).surfaceBody=plainScatterHead n d ++
      [.forRangeDyn "r11_lane" (.constNat 0) (.constNat 6) (.constNat 1) (plainScatterLoop n d)] ++
      plainScatterTail n d := rfl
def biasedScatterWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vmul_1_ptr : RegionName := scratch.weighted
  let vscatter_ptr : RegionName := scratch.scattered
  triton {
    r12_z = tl.arange($(n))
    r12_value = tl.broadcast_to(0.0, [$(n)])
    for r12_lane in range($(6)) {
      r12_value = tl.where(tl.load($(vsort_index_ptr) + ((((r12_z / $(128)) % $(256)) * $(128)) + (r12_lane % $(128))), dtype=tl.int64) == tl.cast((r12_z % $(128)), tl.int64), tl.load($(vmul_1_ptr) + ((((r12_z / $(128)) % $(256)) * $(6)) + (r12_lane % $(6))), dtype=tl.float32), r12_value)
    }
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(n)])
    tl.store($(vscatter_ptr) + r12_z, r12_value)
  }

def biasedScatterHead (n : Nat) (d : Scratch) := (biasedScatterWidth n d).surfaceBody.take 2

def biasedScatterLoop (n : Nat) (d : Scratch) :=
  match ((biasedScatterWidth n d).surfaceBody.drop 2).head? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []

def biasedScatterTail (n : Nat) (d : Scratch) := (biasedScatterWidth n d).surfaceBody.drop 3

theorem biasedScatter_code (d : Scratch) :
    (biasedScattered d).surfaceBody=(biasedScatterWidth 32768 d).surfaceBody := rfl

theorem biasedScatter_split (n : Nat) (d : Scratch) :
    (biasedScatterWidth n d).surfaceBody=biasedScatterHead n d ++
      [.forRangeDyn "r12_lane" (.constNat 0) (.constNat 6) (.constNat 1) (biasedScatterLoop n d)] ++
      biasedScatterTail n d := rfl
end
end VeriTile.Triton.FP.RouterScratch
