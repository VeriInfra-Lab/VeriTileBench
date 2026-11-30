import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Positions

open WitnessInput (positions)

set_option maxRecDepth 26000
set_option maxHeartbeats 15000000

abbrev width := 128

def position (lane : Fin width) : Int := positions.getD lane.val 0

private theorem position_range (lane : Fin width) :
    0 ≤ position lane ∧ position lane < width := by
  exact (show ∀ i : Fin width, 0 ≤ position i ∧ position i < width by decide +kernel) lane

def ordinal (lane : Fin width) : Fin width :=
  ⟨(position lane).toNat, by have h := position_range lane; omega⟩

def inverse (row : Fin width) : Fin width :=
  ⟨positions.idxOf (Int.ofNat row.val), by
    have all : ∀ i : Fin width, positions.idxOf (Int.ofNat i.val) < width := by decide +kernel
    exact all row⟩

theorem inverse_row (row : Fin width) : ordinal (inverse row) = row := by
  exact (show ∀ i : Fin width, ordinal (inverse i) = i by decide +kernel) row

theorem inverse_lane (lane : Fin width) : inverse (ordinal lane) = lane := by
  exact (show ∀ i : Fin width, inverse (ordinal i) = i by decide +kernel) lane

private def earlier (lane : Fin width) (other : Nat) : Bool :=
  decide (positions.getD other 0 < position lane ∨
    (positions.getD other 0 = position lane ∧ other < lane.val))

theorem rank (lane : Fin width) :
    ((List.range width).countP (earlier lane) : Int) = position lane := by
  exact (show ∀ i : Fin width, ((List.range width).countP (earlier i) : Int) = position i by
    decide +kernel) lane

theorem selected (row lane : Fin width) :
    position lane = Int.ofNat row.val ↔ lane = inverse row := by
  constructor
  · intro h
    have pos : ordinal lane = row := by apply Fin.ext; simp [ordinal, h]
    rw [← pos, inverse_lane]
  · intro same
    rw [same]
    have h : (position (inverse row)).toNat = row.val := congrArg Fin.val (inverse_row row)
    calc
      position (inverse row) = Int.ofNat (position (inverse row)).toNat :=
        (Int.toNat_of_nonneg (position_range (inverse row)).1).symm
      _ = Int.ofNat row.val := congrArg Int.ofNat h

#axiomsClean inverse_row
#axiomsClean inverse_lane
#axiomsClean rank
#axiomsClean selected

end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.Positions
