import bench.pretrain_kernels.tasks.local_rope.Proofs.FP.Addresses
namespace VeriTile.Triton.FP.RopeLayout

abbrev HalfCoordinate := Fin 2 × Fin 16 × Fin 128 × Fin 64

def inputHalf (i : HalfCoordinate) : Nat :=
  i.1.val*131072+i.2.1.val*8192+i.2.2.1.val*64+i.2.2.2.val

def positionHalf (i : HalfCoordinate) : Nat :=
  i.2.2.1.val*2048+i.1.val*1024+i.2.1.val*64+i.2.2.2.val

def inputHalfCoordinates (i : Nat) : HalfCoordinate :=
  (⟨i/131072%2,Nat.mod_lt _ (by decide)⟩,
   ⟨i/8192%16,Nat.mod_lt _ (by decide)⟩,
   ⟨i/64%128,Nat.mod_lt _ (by decide)⟩,
   ⟨i%64,Nat.mod_lt _ (by decide)⟩)

def positionHalfCoordinates (i : Nat) : HalfCoordinate :=
  (⟨i/1024%2,Nat.mod_lt _ (by decide)⟩,
   ⟨i/64%16,Nat.mod_lt _ (by decide)⟩,
   ⟨i/2048%128,Nat.mod_lt _ (by decide)⟩,
   ⟨i%64,Nat.mod_lt _ (by decide)⟩)

def halfWidth (i : Coordinate) : HalfCoordinate :=
  (i.1,i.2.1,i.2.2.1,⟨i.2.2.2.val%64,Nat.mod_lt _ (by decide)⟩)

def lowerHalf (i : HalfCoordinate) : Coordinate :=
  (i.1,i.2.1,i.2.2.1,⟨i.2.2.2.val,i.2.2.2.isLt.trans (by decide)⟩)

def upperHalf (i : HalfCoordinate) : Coordinate :=
  (i.1,i.2.1,i.2.2.1,⟨i.2.2.2.val+64,by have := i.2.2.2.isLt; omega⟩)

def phaseIndex (i : Coordinate) : Nat := i.2.2.1.val*128+i.2.2.2.val

theorem phaseIndex_bound (i : Coordinate) : phaseIndex i<16384 := by
  have := i.2.2.1.isLt
  have := i.2.2.2.isLt
  unfold phaseIndex
  omega

private theorem half_bounds (b : Fin 2) (h : Fin 16) (p : Fin 128) (d : Fin 64) :
    b.val*131072+h.val*8192+p.val*64+d.val<262144 ∧
    p.val*2048+b.val*1024+h.val*64+d.val<262144 := by
  have := b.isLt
  have := h.isLt
  have := p.isLt
  have := d.isLt
  omega

theorem inputHalf_bound (i : HalfCoordinate) : inputHalf i<262144 :=
  (half_bounds i.1 i.2.1 i.2.2.1 i.2.2.2).1

theorem positionHalf_bound (i : HalfCoordinate) : positionHalf i<262144 :=
  (half_bounds i.1 i.2.1 i.2.2.1 i.2.2.2).2

theorem inputHalf_index (i : Nat) (inside : i<262144) : inputHalf (inputHalfCoordinates i)=i := by
  unfold inputHalf inputHalfCoordinates
  dsimp
  omega

theorem positionHalf_index (i : Nat) (inside : i<262144) : positionHalf (positionHalfCoordinates i)=i := by
  unfold positionHalf positionHalfCoordinates
  dsimp
  omega

theorem inputHalf_coordinates (i : HalfCoordinate) : inputHalfCoordinates (inputHalf i)=i := by
  rcases i with ⟨b,h,p,d⟩
  have := b.isLt
  have := h.isLt
  have := p.isLt
  have := d.isLt
  apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  all_goals unfold inputHalfCoordinates inputHalf; dsimp; omega

theorem positionHalf_coordinates (i : HalfCoordinate) : positionHalfCoordinates (positionHalf i)=i := by
  rcases i with ⟨b,h,p,d⟩
  have := b.isLt
  have := h.isLt
  have := p.isLt
  have := d.isLt
  apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  all_goals unfold positionHalfCoordinates positionHalf; dsimp; omega

#axiomsClean phaseIndex_bound
#axiomsClean inputHalf_index
#axiomsClean positionHalf_index
#axiomsClean inputHalf_coordinates
#axiomsClean positionHalf_coordinates
end VeriTile.Triton.FP.RopeLayout
