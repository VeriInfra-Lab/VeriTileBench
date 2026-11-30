import bench.pretrain_kernels.tasks.local_route.Proofs.FP.ScratchBase

namespace VeriTile.Triton.FP.RouterScratch
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices

def plainGatheredWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vgather_ptr : RegionName := scratch.gathered
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.load($(vsigmoid_ptr) + ((((r6_z / $(6)) % $(256)) * $(128)) + (tl.load($(vsort_index_ptr) + ((((r6_z / $(6)) % $(256)) * $(128)) + (r6_z % $(6))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vgather_ptr) + r6_z, r6_value)
  }

theorem plainGathered_source (d : Scratch) :
    (plainGathered d).surfaceBody=(plainGatheredWidth 1536 d).surfaceBody := rfl
def biasedGatheredWidth (n : Nat) (scratch : Scratch) : ComputeKernel :=
  let vsigmoid_ptr : RegionName := scratch.sigmoid
  let vsort_index_ptr : RegionName := scratch.sortedIndex
  let vgather_1_ptr : RegionName := scratch.gathered
  triton {
    r7_z = tl.arange($(n))
    r7_value = tl.load($(vsigmoid_ptr) + ((((r7_z / $(6)) % $(256)) * $(128)) + (tl.load($(vsort_index_ptr) + ((((r7_z / $(6)) % $(256)) * $(128)) + (r7_z % $(6))), dtype=tl.int64) % $(128))), dtype=tl.float32)
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vgather_1_ptr) + r7_z, r7_value)
  }

theorem biasedGathered_source (d : Scratch) :
    (biasedGathered d).surfaceBody=(biasedGatheredWidth 1536 d).surfaceBody := rfl

def selectedIndexAddress (z : Nat) :=
  ((z/6)%256)*128+z%6

theorem selected_index_bound (z : Nat) : selectedIndexAddress z<32768 := by
  have a := Nat.mod_lt (z/6) (by decide : 0<256)
  have b := Nat.mod_lt z (by decide : 0<6)
  unfold selectedIndexAddress
  omega

/-- Signed division in the embedded source truncates the quotient before the
remainder is cast back to a natural memory offset. -/
def signedRest (n : Int) :=
  n - 128 * (if n < 0 then -( (-n)/128) else n/128)

theorem signedRest_upper (n : Int) : signedRest n<128 := by
  unfold signedRest
  split <;> omega

def gatheredInputAddress (z : Nat) (picked : Int) :=
  (Int.ofNat (((z/6)%256)*128) + signedRest picked).toNat

theorem gather_address_bound (z : Nat) (picked : Int) : gatheredInputAddress z picked<32768 := by
  have row := Nat.mod_lt (z/6) (by decide : 0<256)
  have baseNat : ((z/6)%256)*128 ≤ 32640 := by omega
  have base : Int.ofNat (((z/6)%256)*128) ≤ 32640 := Int.ofNat_le.mpr baseNat
  have lane := signedRest_upper picked
  unfold gatheredInputAddress
  omega

def gatherSourceCell {α : Type} [Inhabited α] (d : Scratch) (s : State α) (z : Nat) : Cell α :=
  let pick := (s.mem d.sortedIndex (selectedIndexAddress z)).read .int
  s.mem d.sigmoid (gatheredInputAddress z pick)

end
end VeriTile.Triton.FP.RouterScratch
