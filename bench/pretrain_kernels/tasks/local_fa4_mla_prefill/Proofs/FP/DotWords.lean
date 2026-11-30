import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.RowFold
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SelectedWords

namespace VeriTile.Triton.FP.FA4MLA
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

theorem foldl_words {α : Type} (inputs : List α)
    (product : α → FP.Value .fp32) (accumulator : FP.Value .fp32) :
    inputs.foldl (fun acc i => store32 (FP.add .ieeeValue acc.f32 (product i)))
        (store32 accumulator) =
      store32 (inputs.foldl (fun acc i => FP.add .ieeeValue acc (product i)) accumulator) := by
  induction inputs generalizing accumulator with
  | nil => rfl
  | cons i tail ih =>
    simpa only [List.foldl_cons, store32] using ih (FP.add .ieeeValue accumulator (product i))

def dotWords16 {m k n : Nat} (left : Values Word .bf16 [m,k])
    (right : Values Word .bf16 [k,n]) (i : TileIndex [m,n]) : FP.Value .fp32 :=
  (List.finRange k).foldl (fun acc p => FP.add .ieeeValue acc
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1,p,PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (right (p,i.2.1,PUnit.unit)).bf))) zero32

def dotWords32 {m k n : Nat} (left : Values Word .real [m,k])
    (right : Values Word .real [k,n]) (i : TileIndex [m,n]) : FP.Value .fp32 :=
  (List.finRange k).foldl (fun acc p => FP.add .ieeeValue acc
    (FP.mul .ieeeValue (left (i.1,p,PUnit.unit)).f32 (right (p,i.2.1,PUnit.unit)).f32)) zero32

theorem dot_zero_literal (rest : Algebra Word) :
    (scalar (arithmetic rest)).literal (some .fp32) .fp32 0 = store32 zero32 := by
  simp [scalar,arithmetic,VeriTile.Triton.FP.PermuteProbabilityPair.model,
    VeriTile.Triton.FP.PermutePair.profile,zero32]

theorem ordered_dot_bf16 (rest : Algebra Word) {m k n : Nat}
    (left : Values Word .bf16 [m,k]) (right : Values Word .bf16 [k,n]) (i : TileIndex [m,n]) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i =
      store32 (dotWords16 left right i) := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values,dot_zero_literal]
  exact foldl_words (List.finRange k)
    (fun p => FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (row,p,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (p,col,PUnit.unit)).bf)) zero32

theorem ordered_dot_fp32 (rest : Algebra Word) {m k n : Nat}
    (left : Values Word .real [m,k]) (right : Values Word .real [k,n]) (i : TileIndex [m,n]) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] left right i =
      store32 (dotWords32 left right i) := by
  rcases i with ⟨row,col,⟨⟩⟩
  simp only [values,dot_zero_literal]
  exact foldl_words (List.finRange k)
    (fun p => FP.mul .ieeeValue (left (row,p,PUnit.unit)).f32 (right (p,col,PUnit.unit)).f32) zero32

theorem zero_products {n : Nat} (p : Fin n → FP.Value .fp32) (allZero : ∀ j, p j = zero32) :
    (List.finRange n).foldl (fun acc j => FP.add .ieeeValue acc (p j)) zero32 = zero32 := by
  apply foldl_fixed
  intro j _
  rw [allZero j]
  decide +kernel

theorem isolated_overflow {n : Nat} (p : Fin n → FP.Value .fp32) (target : Fin n)
    (overflows : p target = positiveInfinity) (zeroElsewhere : ∀ j, j ≠ target → p j = zero32) :
    (List.finRange n).foldl (fun acc j => FP.add .ieeeValue acc (p j)) zero32 = positiveInfinity := by
  apply foldl_trigger _ _ target _ _ (fun a => a = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ different
    subst a
    rw [zeroElsewhere j different]
    decide +kernel
  · intro a ha
    subst a
    rw [overflows]
    decide +kernel
  · intro j _ different
    rw [zeroElsewhere j different]
    decide +kernel

theorem nan_products {n : Nat} (p : Fin n → FP.Value .fp32) (fit : 0 < n)
    (allNaN : ∀ j, p j = nan32) :
    (List.finRange n).foldl (fun acc j => FP.add .ieeeValue acc (p j)) zero32 = nan32 := by
  apply foldl_trigger _ _ (⟨0,fit⟩ : Fin n) _ _ (fun a => a = zero32 ∨ a = nan32)
  · exact Or.inl rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ _
    rw [allNaN j]
    rcases ha with rfl | rfl <;> exact Or.inr (by decide +kernel)
  · intro a ha
    rw [allNaN]
    rcases ha with rfl | rfl <;> decide +kernel
  · intro j _ _
    rw [allNaN]
    decide +kernel

#axiomsClean dot_zero_literal
#axiomsClean foldl_words
#axiomsClean ordered_dot_bf16
#axiomsClean ordered_dot_fp32
#axiomsClean zero_products
#axiomsClean isolated_overflow
#axiomsClean nan_products
end
end VeriTile.Triton.FP.FA4MLA
