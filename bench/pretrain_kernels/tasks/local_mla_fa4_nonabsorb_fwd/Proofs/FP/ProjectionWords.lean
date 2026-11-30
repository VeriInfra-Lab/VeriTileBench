import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (scalar values)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
attribute [local irreducible] List.finRange TileShape.allIndices

def initialLatent (active : Bool) : FP.Value .bf16 :=
  if active then sixteen16 else plus16

def initialLatent32 (active : Bool) : FP.Value .fp32 :=
  if active then sixteen32 else zero32

theorem initial_path (active : Bool) :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16)
      (FP.cast .fp32 .ieeeValue (initialLatent active)) = initialLatent32 active ∧
    FP.add .ieeeValue zero32 (initialLatent32 active) = initialLatent32 active ∧
    FP.add .ieeeValue (initialLatent32 active) zero32 = initialLatent32 active ∧
    FP.cast .bf16 .ieeeValue (initialLatent32 active) = initialLatent active := by
  cases active <;> decide +kernel

theorem initial_projection_word {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (active : Bool)
    (atZero : lhs (i.1,⟨0,positive⟩,PUnit.unit)=store16 one16 ∧
      rhs (⟨0,positive⟩,i.2.1,PUnit.unit)=store16 (initialLatent active))
    (trailing : ∀ l : Fin k, l.val≠0 →
      lhs (i.1,l,PUnit.unit)=store16 plus16 ∧ rhs (l,i.2.1,PUnit.unit)=store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i)) = bf (initialLatent active) := by
  have current := initial_path active
  have selected : values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i =
      store32 (initialLatent32 active) := by
    apply sparse_dot_bf16 rest positive lhs rhs i (initialLatent32 active) _ _ current.2.1 current.2.2.1
    · rw [atZero.1,atZero.2]
      exact current.1
    · intro l other
      obtain ⟨left,right⟩ := trailing l other
      rw [left,right]
      decide +kernel
  rw [selected]
  change bf (FP.cast .bf16 .ieeeValue (initialLatent32 active))=_
  rw [current.2.2.2]

theorem reform_token (row lane : Nat) (hr : row<256) (hl : lane<512) :
    ((row*512+lane)/65536%2)*65536 + ((row*512+lane)/512%128)*512 +
      (row*512+lane)%512 = row*512+lane := by omega

theorem token_index (row lane : Nat) (hl : lane<512) :
    tokens (row*512+lane) = if lane=0 then one16 else plus16 := by
  simp [tokens,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hl]

theorem query_front (row lane : Nat) (hl : lane<512) :
    (if (row*512+lane)%512=0 then sixteen16 else plus16) =
      if lane=0 then sixteen16 else plus16 := by
  simp [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hl]

theorem key_front (row lane : Nat) (hl : lane<512) :
    (if (row*512+lane)/512<256 ∧ (row*512+lane)%512=0 then sixteen16 else plus16) =
      if row<256 ∧ lane=0 then sixteen16 else plus16 := by
  have norm : (row*512+lane)/512=row := by omega
  simp [norm,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hl]

#axiomsClean initial_path
#axiomsClean initial_projection_word
#axiomsClean reform_token
#axiomsClean token_index
#axiomsClean query_front
#axiomsClean key_front
end
end VeriTile.Triton.FP.NonAbsorbWideScore
