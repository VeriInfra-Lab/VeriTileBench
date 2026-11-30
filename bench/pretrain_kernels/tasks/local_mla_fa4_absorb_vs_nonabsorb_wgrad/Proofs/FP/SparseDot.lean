import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_trigger foldl_words foldl_fixed)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic dot_zero_literal)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
noncomputable section
attribute [local irreducible] List.finRange

theorem sum_single {width : Nat} (lane : Fin width) (products : Fin width → FP.Value .fp32)
    (word : FP.Value .fp32) (atLane : products lane = word)
    (offLane : ∀ i : Fin width, i ≠ lane → products i = zero32)
    (addLeft : FP.add .ieeeValue zero32 word = word)
    (addRight : FP.add .ieeeValue word zero32 = word) :
    (List.finRange width).foldl (fun acc i => FP.add .ieeeValue acc (products i)) zero32 = word := by
  apply foldl_trigger _ _ lane _ _ (fun acc => acc = zero32)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro acc isZero i _ other
    rw [isZero, offLane i other]
    decide +kernel
  · intro acc isZero
    rw [isZero, atLane]
    exact addLeft
  · intro i _ other
    rw [offLane i other]
    exact addRight

theorem bf16_product (rest : Algebra Word) {m k n : Nat} (lane : Fin k)
    (lhs : Values Word .bf16 [m,k]) (rhs : Values Word .bf16 [k,n])
    (target : TileIndex [m,n]) (word : FP.Value .fp32)
    (atLane : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (target.1,lane,PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (lane,target.2.1,PUnit.unit)).bf) = word)
    (offLane : ∀ i : Fin k, i ≠ lane →
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (target.1,i,PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (rhs (i,target.2.1,PUnit.unit)).bf) = zero32)
    (addLeft : FP.add .ieeeValue zero32 word = word)
    (addRight : FP.add .ieeeValue word zero32 = word) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs target = store32 word := by
  rcases target with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let mul (i : Fin k) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (lhs (row,i,PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (rhs (i,col,PUnit.unit)).bf)
  exact (foldl_words (List.finRange k) mul zero32).trans
    (congrArg store32 (sum_single lane mul word atLane offLane addLeft addRight))

theorem fp32_product (rest : Algebra Word) {m k n : Nat} (lane : Fin k)
    (lhs : Values Word .real [m,k]) (rhs : Values Word .real [k,n])
    (target : TileIndex [m,n]) (word : FP.Value .fp32)
    (atLane : FP.mul .ieeeValue (lhs (target.1,lane,PUnit.unit)).f32
      (rhs (lane,target.2.1,PUnit.unit)).f32 = word)
    (offLane : ∀ i : Fin k, i ≠ lane →
      FP.mul .ieeeValue (lhs (target.1,i,PUnit.unit)).f32 (rhs (i,target.2.1,PUnit.unit)).f32 = zero32)
    (addLeft : FP.add .ieeeValue zero32 word = word)
    (addRight : FP.add .ieeeValue word zero32 = word) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs target = store32 word := by
  rcases target with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let mul (i : Fin k) := FP.mul .ieeeValue
    (lhs (row,i,PUnit.unit)).f32 (rhs (i,col,PUnit.unit)).f32
  exact (foldl_words (List.finRange k) mul zero32).trans
    (congrArg store32 (sum_single lane mul word atLane offLane addLeft addRight))

private theorem sum_first_two (terms : Fin 256 → FP.Value .fp32) (word : FP.Value .fp32)
    (firstTwo : FP.add .ieeeValue (FP.add .ieeeValue zero32 (terms 0)) (terms 1) = word)
    (other : ∀ i : Fin 256, 2 ≤ i.val → terms i = zero32)
    (after : FP.add .ieeeValue word zero32 = word) :
    (List.finRange 256).foldl (fun acc lane => FP.add .ieeeValue acc (terms lane)) zero32 = word := by
  rw [List.finRange_succ, List.foldl_cons]
  rw [List.finRange_succ (n := 254)]
  simp only [List.map_cons, List.foldl_cons]
  change ((List.finRange 254).map Fin.succ |>.map Fin.succ).foldl
      (fun acc lane => FP.add .ieeeValue acc (terms lane))
      (FP.add .ieeeValue (FP.add .ieeeValue zero32 (terms 0)) (terms 1)) = word
  rw [firstTwo]
  apply foldl_fixed
  intro lane member
  obtain ⟨mid, inMid, rfl⟩ := List.mem_map.mp member
  obtain ⟨before, _, rfl⟩ := List.mem_map.mp inMid
  rw [other _ (by simp), after]

theorem bf16_first_two (rest : Algebra Word) {m n : Nat}
    (lhs : Values Word .bf16 [m, 256]) (rhs : Values Word .bf16 [256, n])
    (target : TileIndex [m,n]) (word : FP.Value .fp32)
    (firstTwo :
      let terms (i : Fin 256) :=
        FP.mul .ieeeValue
          (FP.cast .fp32 .ieeeValue (lhs (target.1, i, PUnit.unit)).bf)
          (FP.cast .fp32 .ieeeValue (rhs (i, target.2.1, PUnit.unit)).bf)
      FP.add .ieeeValue (FP.add .ieeeValue zero32 (terms 0)) (terms 1) = word)
    (other : ∀ i : Fin 256, 2 ≤ i.val → FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (lhs (target.1, i, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (i, target.2.1, PUnit.unit)).bf) = zero32)
    (after : FP.add .ieeeValue word zero32 = word) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs target = store32 word := by
  rcases target with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let product (i : Fin 256) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (lhs (row, i, PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (rhs (i, col, PUnit.unit)).bf)
  exact (foldl_words (List.finRange 256) product zero32).trans
    (congrArg store32 (sum_first_two product word firstTwo other after))

theorem narrowed_word (rest : Algebra Word) (acc : FP.Value .fp32) (out : FP.Value .bf16)
    (rounded : FP.cast .bf16 .ieeeValue acc = out) :
    Cell.mk .bf16 ((VeriTile.Triton.FP.NonAbsorbWideScore.model rest).cast none .fp32 .bf16 (store32 acc)) =
      VeriTile.Triton.FP.NonAbsorbWideScore.bf out :=
  congrArg VeriTile.Triton.FP.NonAbsorbWideScore.bf rounded

#axiomsClean narrowed_word

#axiomsClean bf16_first_two

#axiomsClean sum_single
#axiomsClean bf16_product
#axiomsClean fp32_product

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseDot
