import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ScoreWitness
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.DotWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 12000000

def keyWeight (active : Bool) : FP.Value .bf16 :=
  if active then ScoreWitness.keyWeight else plus16

def absorbed (active : Bool) : FP.Value .bf16 :=
  if active then ScoreWitness.absorbed else plus16

private def product (a b : FP.Value .bf16) : FP.Value .fp32 :=
  FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue a) (FP.cast .fp32 .ieeeValue b)

private theorem key_rounding (active : Bool) :
    let word := product ScoreWitness.keyLatent (keyWeight active)
    FP.add .ieeeValue zero32 word = word ∧
    FP.add .ieeeValue word zero32 = word ∧
    FP.cast .bf16 .ieeeValue word = headLane Bool.false active := by
  cases active <;> decide +kernel

private theorem absorbed_rounding (active : Bool) :
    let word := product queryWord (keyWeight active)
    FP.add .ieeeValue zero32 word = word ∧
    FP.add .ieeeValue word zero32 = word ∧
    FP.cast .bf16 .ieeeValue word = absorbed active := by
  cases active <;> decide +kernel

private theorem latent_times_zero : product ScoreWitness.keyLatent plus16 = zero32 := by
  decide +kernel

private theorem zeros : product plus16 plus16 = zero32 := by
  decide +kernel

theorem projected_key {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (active : Bool)
    (latent : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store16 ScoreWitness.keyLatent)
    (weight : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 (keyWeight active))
    (zerosAfter : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) =
      bf (headLane Bool.false active) := by
  let word := product ScoreWitness.keyLatent (keyWeight active)
  have coeff := key_rounding active
  have sum : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i = store32 word := by
    apply sparse_dot_bf16 rest positive left right i word _ _ coeff.1 coeff.2.1
    · rw [latent,weight]
      rfl
    · intro l later
      rw [latent,zerosAfter l later]
      exact latent_times_zero
  rw [sum]
  change bf (FP.cast .bf16 .ieeeValue word) = _
  rw [coeff.2.2]

theorem absorbed_query {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (active : Bool)
    (query : left (i.1,⟨0,positive⟩,PUnit.unit) = store16 queryWord)
    (weight : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 (keyWeight active))
    (leftZero : ∀ l : Fin k, l.val ≠ 0 → left (i.1,l,PUnit.unit) = store16 plus16)
    (rightZero : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) =
      bf (absorbed active) := by
  let word := product queryWord (keyWeight active)
  have coeff := absorbed_rounding active
  have sum : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i = store32 word := by
    apply sparse_dot_bf16 rest positive left right i word _ _ coeff.1 coeff.2.1
    · rw [query,weight]
      rfl
    · intro l later
      rw [leftZero l later,rightZero l later]
      exact zeros
  rw [sum]
  change bf (FP.cast .bf16 .ieeeValue word) = _
  rw [coeff.2.2]

private theorem latent_score_sums :
    FP.add .ieeeValue zero32 scoreWord = scoreWord ∧
    FP.add .ieeeValue scoreWord zero32 = scoreWord ∧
    product plus16 ScoreWitness.keyLatent = zero32 := by
  decide +kernel

theorem candidate_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (i : TileIndex [m,n])
    (query : left (i.1,⟨0,positive⟩,PUnit.unit) =
      store32 (FP.cast .fp32 .ieeeValue ScoreWitness.absorbed))
    (latent : ∀ l : Fin k, right (l,i.2.1,PUnit.unit) =
      store32 (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent))
    (unused : ∀ l : Fin k, l.val ≠ 0 → left (i.1,l,PUnit.unit) = store32 zero32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 scoreWord := by
  apply sparse_dot_fp32 rest positive left right i scoreWord _ _
    latent_score_sums.1 latent_score_sums.2.1
  · rw [query,latent]
    exact ScoreWitness.candidate_score_rounds.1
  · intro l later
    rw [unused l later,latent]
    change FP.mul .ieeeValue zero32 (FP.cast .fp32 .ieeeValue ScoreWitness.keyLatent) = zero32
    decide +kernel

/-- Every term of the rotary dot is a product of two positive zeros. -/
theorem zero_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (i : TileIndex [m,n])
    (leftZero : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store32 zero32)
    (rightZero : ∀ l : Fin k, right (l,i.2.1,PUnit.unit) = store32 zero32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 zero32 := by
  have mulZero := zero_ones.2.2.2.2.2.2.1
  have addZero := zero_ones.2.2.2.2.2.2.2
  apply sparse_dot_fp32 rest positive left right i zero32 _ _ addZero addZero
  · rw [leftZero,rightZero]
    exact mulZero
  · intro l _
    rw [leftZero l,rightZero l]
    exact mulZero

#axiomsClean zero_score
#axiomsClean projected_key
#axiomsClean absorbed_query
#axiomsClean candidate_score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.DotWords
