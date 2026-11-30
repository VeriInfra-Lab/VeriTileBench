import VeriTile.Meta.StatementAudit
import Mathlib.Tactic

namespace VeriTile.Triton.FP.RopeLayout

abbrev Coordinate := Fin 2 × Fin 16 × Fin 128 × Fin 128

def inputLayout (i : Coordinate) : Nat :=
  i.1.val*262144+i.2.1.val*16384+i.2.2.1.val*128+i.2.2.2.val

def positionLayout (i : Coordinate) : Nat :=
  i.2.2.1.val*4096+i.1.val*2048+i.2.1.val*128+i.2.2.2.val

def inputCoordinates (i : Nat) : Coordinate :=
  (⟨i/262144%2,Nat.mod_lt _ (by decide)⟩,
   ⟨i/16384%16,Nat.mod_lt _ (by decide)⟩,
   ⟨i/128%128,Nat.mod_lt _ (by decide)⟩,
   ⟨i%128,Nat.mod_lt _ (by decide)⟩)

def positionCoordinates (i : Nat) : Coordinate :=
  (⟨i/2048%2,Nat.mod_lt _ (by decide)⟩,
   ⟨i/128%16,Nat.mod_lt _ (by decide)⟩,
   ⟨i/4096%128,Nat.mod_lt _ (by decide)⟩,
   ⟨i%128,Nat.mod_lt _ (by decide)⟩)

private theorem coordinates_bound (b : Fin 2) (h : Fin 16) (p d : Fin 128) :
    b.val*262144+h.val*16384+p.val*128+d.val<524288 ∧
    p.val*4096+b.val*2048+h.val*128+d.val<524288 := by
  have bFit := b.isLt
  have hFit := h.isLt
  have pFit := p.isLt
  have dFit := d.isLt
  omega

theorem inputLayout_bound (i : Coordinate) : inputLayout i < 524288 :=
  (coordinates_bound i.1 i.2.1 i.2.2.1 i.2.2.2).1

theorem positionLayout_bound (i : Coordinate) : positionLayout i < 524288 :=
  (coordinates_bound i.1 i.2.1 i.2.2.1 i.2.2.2).2

theorem input_index (i : Nat) (inside : i<524288) : inputLayout (inputCoordinates i)=i := by
  unfold inputLayout inputCoordinates
  dsimp
  omega

theorem position_index (i : Nat) (inside : i<524288) : positionLayout (positionCoordinates i)=i := by
  unfold positionLayout positionCoordinates
  dsimp
  omega

theorem input_coordinates (i : Coordinate) : inputCoordinates (inputLayout i)=i := by
  rcases i with ⟨b,h,p,d⟩
  have bFit := b.isLt
  have hFit := h.isLt
  have pFit := p.isLt
  have dFit := d.isLt
  apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  all_goals
    unfold inputCoordinates inputLayout
    dsimp
    omega

theorem position_coordinates (i : Coordinate) : positionCoordinates (positionLayout i)=i := by
  rcases i with ⟨b,h,p,d⟩
  have bFit := b.isLt
  have hFit := h.isLt
  have pFit := p.isLt
  have dFit := d.isLt
  apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  all_goals
    unfold positionCoordinates positionLayout
    dsimp
    omega

#axiomsClean input_index
#axiomsClean position_index
#axiomsClean input_coordinates
#axiomsClean position_coordinates
end VeriTile.Triton.FP.RopeLayout
