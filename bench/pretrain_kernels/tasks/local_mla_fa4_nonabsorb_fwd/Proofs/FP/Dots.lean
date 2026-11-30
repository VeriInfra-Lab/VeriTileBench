import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA
  (foldl_fixed foldl_trigger foldl_words
    positiveInfinity positiveInf16 negativeInfinity nan32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 13000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem one_product {n : Nat} (positive : 0<n) (p : Fin n → FP.Value .fp32)
    (word : FP.Value .fp32)
    (first : p ⟨0,positive⟩=word)
    (trailing : ∀ j : Fin n, j.val≠0 → p j=zero32)
    (start : FP.add .ieeeValue zero32 word=word)
    (stop : FP.add .ieeeValue word zero32=word) :
    (List.finRange n).foldl (fun a i => FP.add .ieeeValue a (p i)) zero32=word := by
  let target : Fin n := ⟨0,positive⟩
  apply foldl_trigger _ _ target _ _ (fun a=>a=zero32)
  · rfl
  · simp
  · exact List.nodup_finRange n
  · intro a known i _ other
    subst a
    have nz : i.val≠0 := fun eq => other (Fin.ext eq)
    rw [trailing i nz]
    decide +kernel
  · intro a known
    subst a
    rw [first]
    exact start
  · intro i _ other
    have nz : i.val≠0 := fun eq => other (Fin.ext eq)
    rw [trailing i nz]
    exact stop

theorem dot_zero_literal (rest : Algebra Word) :
    (scalar (arithmetic rest)).literal (some .fp32) .fp32 0=store32 zero32 := by
  simp [scalar,arithmetic,FA4MLA.arithmetic,FA4MLA.elementary,elementary,literals,
    VeriTile.Triton.FP.PermuteProbabilityPair.model,VeriTile.Triton.FP.PermutePair.profile,zero32]

theorem sparse_dot_bf16 {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n])
    (i : TileIndex [m,n]) (word : FP.Value .fp32)
    (atZero : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (i.1,⟨0,positive⟩,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (⟨0,positive⟩,i.2.1,PUnit.unit)).bf)=word)
    (elseZero : ∀ l : Fin k, l.val ≠ 0 →
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (i.1,l,PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (rhs (l,i.2.1,PUnit.unit)).bf)=zero32)
    (start : FP.add .ieeeValue zero32 word=word)
    (stop : FP.add .ieeeValue word zero32=word) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs i=store32 word := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values,dot_zero_literal]
  let p (l : Fin k) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (lhs (row,l,PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (rhs (l,col,PUnit.unit)).bf)
  exact (foldl_words (List.finRange k) p zero32).trans
    (congrArg store32 (one_product positive p word atZero elseZero start stop))

theorem sparse_dot_fp32 {m k n : Nat} (rest : Algebra Word) (positive : 0<k)
    (lhs : Values Word .real [m,k]) (rhs : Values Word .real [k,n])
    (i : TileIndex [m,n]) (word : FP.Value .fp32)
    (atZero : FP.mul .ieeeValue (lhs (i.1,⟨0,positive⟩,PUnit.unit)).f32
      (rhs (⟨0,positive⟩,i.2.1,PUnit.unit)).f32=word)
    (elseZero : ∀ l : Fin k, l.val ≠ 0 →
      FP.mul .ieeeValue (lhs (i.1,l,PUnit.unit)).f32 (rhs (l,i.2.1,PUnit.unit)).f32=zero32)
    (start : FP.add .ieeeValue zero32 word=word)
    (stop : FP.add .ieeeValue word zero32=word) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs i=store32 word := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values,dot_zero_literal]
  let p (l : Fin k) := FP.mul .ieeeValue (lhs (row,l,PUnit.unit)).f32
    (rhs (l,col,PUnit.unit)).f32
  exact (foldl_words (List.finRange k) p zero32).trans
    (congrArg store32 (one_product positive p word atZero elseZero start stop))

theorem zero_ones :
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) zero32=zero32 ∧
    FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue one16) sixteen32=sixteen32 ∧
    FP.add .ieeeValue zero32 sixteen32=sixteen32 ∧
    FP.add .ieeeValue sixteen32 zero32=sixteen32 ∧
    FP.cast .bf16 .ieeeValue sixteen32=sixteen16 ∧
    FP.cast .fp32 .ieeeValue plus16=zero32 ∧
    FP.mul .ieeeValue zero32 zero32=zero32 ∧
    FP.add .ieeeValue zero32 zero32=zero32 := by
  decide +kernel

theorem nan_propagation :
    FP.mul .ieeeValue nan32 zero32=nan32 ∧
    FP.add .ieeeValue nan32 nan32=nan32 ∧
    FP.div .ieeeValue nan32 nan32=nan32 ∧
    FP.mul .ieeeValue one32 zero32=zero32 ∧
    FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue nan32)=nan32 ∧
    FP.cast .bf16 .ieeeValue zero32=plus16 := by
  decide +kernel

#axiomsClean one_product
#axiomsClean sparse_dot_bf16
#axiomsClean sparse_dot_fp32
#axiomsClean zero_ones
#axiomsClean nan_propagation
end
end VeriTile.Triton.FP.NonAbsorbWideScore
