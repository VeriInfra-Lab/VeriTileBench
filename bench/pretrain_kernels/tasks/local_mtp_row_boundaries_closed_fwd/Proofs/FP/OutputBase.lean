import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Frames
import bench.pretrain_kernels.tasks.local_mtp_row_boundaries_closed_fwd.Proofs.FP.Counts

namespace VeriTile.Triton.FP.MTPBoundary
open VeriTile Triton
open VeriTile.Triton.FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Frames Window)
noncomputable section

def BoundaryPair (a c : Lane) (j : Fin 2) : Int :=
  if j.val=0 then Int.ofNat (a.val+1) else Int.ofNat (c.val+1)

def boundaryWord (a c : Lane) (i : Nat) : Int :=
  if i<1 then 0 else if i=1 then Int.ofNat (a.val+1) else if i=2 then Int.ofNat (c.val+1) else 128

theorem boundaryWord_small (a c : Lane) (i : Nat) : 0≤boundaryWord a c i ∧ boundaryWord a c i≤128 := by
  have ha:=a.isLt
  have hc:=c.isLt
  unfold boundaryWord
  split
  · omega
  · split
    · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (show a.val + 1 ≤ 128 by omega)⟩
    · split
      · exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (show c.val + 1 ≤ 128 by omega)⟩
      · omega

theorem boundaryPair_word (a c : Lane) (i : Nat) (positive : ¬i<1) (small : i<3) :
    BoundaryPair a c ⟨i-1,by omega⟩=boundaryWord a c i := by
  have bounds : i=1∨i=2 := by omega
  rcases bounds with rfl|rfl <;> rfl

def SmallFP64Cast {α : Type} (M : Algebra α) : Prop :=
  ∀ x : Int, 0≤x → x≤128 →
    M.cast (some .fp64) .real .real (M.fromInt none x)=M.fromInt none x

def CastWord {α : Type} (M : Algebra α) (a c : Lane) (i : Nat) : Cell α :=
  Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none (boundaryWord a c i)))

def ConstantWords {α : Type} [Inhabited α] (s : State α) : Prop :=
  ∀ j : Fin 2, (s.mem "constant32f19ce4c2" j.val).read .int=128

structure FinalBounds (n : Nat) (isOpen : Bool) (b : RegionName→Nat) : Prop where
  sorted : 127≤b "vsort_value"
  stack : 2≤b "candidate_vstack"
  constant : isOpen=Bool.true → 2≤b "constant32f19ce4c2"
  oldInt : n≤b "vcat"
  old64 : n≤b "vto_copy"
  oldBF16 : n≤b "vto_copy_1"
  newInt : n≤b "candidate_vcat"
  newBF16 : n≤b "candidate_vto_copy_1"
  out : n≤b "out"

end
end VeriTile.Triton.FP.MTPBoundary
