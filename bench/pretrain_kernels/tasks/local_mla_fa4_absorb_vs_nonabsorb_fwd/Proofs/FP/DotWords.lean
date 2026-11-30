import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (positiveInfinity positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (arithmetic model one16 queryWord keyWord scoreWord bf sparse_dot_bf16 sparse_dot_fp32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private def widen (x : FP.Value .bf16) : FP.Value .fp32 := FP.cast .fp32 .ieeeValue x

def queryHead (active : Bool) : FP.Value .bf16 :=
  if active then one16 else plus16

private theorem query_head_arithmetic (active : Bool) :
    FP.mul .ieeeValue (widen one16) (widen (queryHead active)) = widen (queryHead active) ∧
    FP.add .ieeeValue zero32 (widen (queryHead active)) = widen (queryHead active) ∧
    FP.add .ieeeValue (widen (queryHead active)) zero32 = widen (queryHead active) ∧
    FP.cast .bf16 .ieeeValue (widen (queryHead active)) = queryHead active := by
  cases active <;> decide +kernel

theorem query_projection {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (active : Bool)
    (query : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store16 one16)
    (weight : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 (queryHead active))
    (unused : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (queryHead active) := by
  have coefficient := query_head_arithmetic active
  have dot : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i =
      store32 (widen (queryHead active)) := by
    apply sparse_dot_bf16 rest positive left right i (widen (queryHead active))
    · rw [query,weight]
      exact coefficient.1
    · intro l nonzero
      rw [query,unused l nonzero]
      decide +kernel
    · exact coefficient.2.1
    · exact coefficient.2.2.1
  rw [dot]
  change bf (FP.cast .bf16 .ieeeValue (widen (queryHead active))) = bf (queryHead active)
  exact congrArg bf coefficient.2.2.2

theorem projected_key {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n])
    (latent : ∀ l : Fin k, left (i.1,l,PUnit.unit) = store16 queryWord)
    (weight : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 keyWord)
    (unused : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf positiveInf16 := by
  have dot : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i = store32 scoreWord := by
    apply sparse_dot_bf16 rest positive left right i scoreWord
    · rw [latent,weight]
      decide +kernel
    · intro l nonzero
      rw [latent,unused l nonzero]
      decide +kernel
    · decide +kernel
    · decide +kernel
  rw [dot]
  change bf (FP.cast .bf16 .ieeeValue scoreWord) = bf positiveInf16
  exact congrArg bf (by decide +kernel)

theorem absorbed_query {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n])
    (i : TileIndex [m,n])
    (query : left (i.1,⟨0,positive⟩,PUnit.unit) = store16 one16)
    (weight : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store16 keyWord)
    (unusedL : ∀ l : Fin k, l.val ≠ 0 → left (i.1,l,PUnit.unit) = store16 plus16)
    (unusedR : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store16 plus16) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf keyWord := by
  have dot : values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i = store32 (widen keyWord) := by
    apply sparse_dot_bf16 rest positive left right i (widen keyWord)
    · rw [query,weight]
      decide +kernel
    · intro l nonzero
      rw [unusedL l nonzero,unusedR l nonzero]
      decide +kernel
    · decide +kernel
    · decide +kernel
  rw [dot]
  change bf (FP.cast .bf16 .ieeeValue (widen keyWord)) = bf keyWord
  exact congrArg bf (by decide +kernel)

theorem reference_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (i : TileIndex [m,n])
    (query : left (i.1,⟨0,positive⟩,PUnit.unit) = store32 (widen one16))
    (key : right (⟨0,positive⟩,i.2.1,PUnit.unit) = store32 (widen positiveInf16))
    (unusedL : ∀ l : Fin k, l.val ≠ 0 → left (i.1,l,PUnit.unit) = store32 zero32)
    (unusedR : ∀ l : Fin k, l.val ≠ 0 → right (l,i.2.1,PUnit.unit) = store32 zero32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 positiveInfinity := by
  apply sparse_dot_fp32 rest positive left right i positiveInfinity
  · rw [query,key]
    decide +kernel
  · intro l nonzero
    rw [unusedL l nonzero,unusedR l nonzero]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem candidate_score {m k n : Nat} (rest : Algebra Word) (positive : 0 < k)
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n])
    (i : TileIndex [m,n])
    (query : left (i.1,⟨0,positive⟩,PUnit.unit) = store32 (widen keyWord))
    (latent : ∀ l : Fin k, right (l,i.2.1,PUnit.unit) = store32 (widen queryWord))
    (unused : ∀ l : Fin k, l.val ≠ 0 → left (i.1,l,PUnit.unit) = store32 zero32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i = store32 scoreWord := by
  apply sparse_dot_fp32 rest positive left right i scoreWord
  · rw [query,latent]
    decide +kernel
  · intro l nonzero
    rw [unused l nonzero,latent]
    decide +kernel
  · decide +kernel
  · decide +kernel

#axiomsClean query_projection
#axiomsClean projected_key
#axiomsClean absorbed_query
#axiomsClean reference_score
#axiomsClean candidate_score

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness
