import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowReduction

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic dot_zero_literal causalOff)
open VeriTile.Triton.FP.FA4MLA (foldl_fixed foldl_words)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_dx.CandidateGradientNormalizeWords
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseValueWords (reference_at_row_one)
open SparseOverflowWords

noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
attribute [local irreducible] List.finRange

private abbrev add := FP.add .ieeeValue (f := .fp32)

/-- The only live summands are the gradients from rows one and two.
This keeps the order of the program's strict FP32 dot product. -/
theorem sum_rows (terms : Fin 128 → FP.Value .fp32) (a b : FP.Value .fp32)
    (first : terms 1 = a) (second : terms 2 = b)
    (blank : ∀ lane : Fin 128, lane.val ≠ 1 → lane.val ≠ 2 → terms lane = zero32)
    (zeroLeft : add zero32 a = a) (zeroRight : add (add a b) zero32 = add a b) :
    (List.finRange 128).foldl (fun total lane => add total (terms lane)) zero32 = add a b := by
  rw [List.finRange_succ, List.finRange_succ (n := 126), List.finRange_succ (n := 125)]
  simp only [List.map_cons, List.foldl_cons]
  change (((List.finRange 125).map Fin.succ).map Fin.succ |>.map Fin.succ).foldl
      (fun total lane => add total (terms lane))
      (add (add (add zero32 (terms 0)) (terms 1)) (terms 2)) = add a b
  have zero : terms 0 = zero32 := blank 0 (by decide) (by decide)
  have bothZero : add zero32 zero32 = zero32 := by decide +kernel
  rw [zero, bothZero, first, second, zeroLeft]
  apply foldl_fixed
  intro lane included
  obtain ⟨i, iMem, sameI⟩ := List.mem_map.mp included
  obtain ⟨j, jMem, sameJ⟩ := List.mem_map.mp iMem
  obtain ⟨k, _, sameK⟩ := List.mem_map.mp jMem
  rw [← sameI, ← sameJ, ← sameK, blank _ (by simp) (by simp), zeroRight]

theorem candidate_probability (row key : Fin 128) :
    probability (row.val * 128 + key.val) = if key.val ≤ row.val then one32 else zero32 := by
  have hr := row.isLt
  have hk := key.isLt
  have rowIndex : (row.val * 128 + key.val) / 128 % 128 = row.val := by omega
  have keyIndex : (row.val * 128 + key.val) % 128 = key.val := by omega
  have mask : causalOff (row.val * 128 + key.val) = decide (row.val < key.val) := by
    unfold causalOff
    rw [rowIndex, keyIndex]
    simp
  unfold probability
  rw [mask]
  by_cases active : key.val ≤ row.val
  · simp only [active, Nat.not_lt.mpr active, decide_false, Bool.false_eq_true, if_false, if_true]
  · simp only [active, Nat.lt_of_not_ge active, decide_true, if_false, if_true]

private theorem reference_padding (key : Fin 128) :
    add zero32 (referenceTerm 1 key) = referenceTerm 1 key ∧
      add (add (referenceTerm 1 key) (referenceTerm 2 key)) zero32 =
        add (referenceTerm 1 key) (referenceTerm 2 key) := by
  unfold referenceTerm
  rw [reference_at_row_one, reference_at_row_two]
  by_cases first : key.val < 2 <;> by_cases second : key.val < 3 <;>
    simp only [first, second, if_true, if_false] <;> decide +kernel

private theorem candidate_padding (key : Fin 128) :
    add zero32 (candidateTerm 1 key) = candidateTerm 1 key ∧
      add (add (candidateTerm 1 key) (candidateTerm 2 key)) zero32 =
        add (candidateTerm 1 key) (candidateTerm 2 key) := by
  unfold candidateTerm
  rw [candidate_probability, candidate_probability]
  rw [show (1 : Fin 128).val = 1 from rfl, show (2 : Fin 128).val = 2 from rfl]
  by_cases first : key.val ≤ 1 <;> by_cases second : key.val ≤ 2 <;>
    simp only [first, second, if_true, if_false] <;> decide +kernel

theorem reference_dot (rest : Algebra Word) {rows cols : Nat}
    (lhs : Values Word .bf16 [rows, 128]) (rhs : Values Word .bf16 [128, cols])
    (target : TileIndex [rows, cols]) (key : Fin 128)
    (termsAre : ∀ lane : Fin 128,
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (lhs (target.1, lane, PUnit.unit)).bf)
        (FP.cast .fp32 .ieeeValue (rhs (lane, target.2.1, PUnit.unit)).bf) =
        if lane.val = 1 then referenceTerm 1 key
        else if lane.val = 2 then referenceTerm 2 key else zero32) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] lhs rhs target =
      store32 (add (referenceTerm 1 key) (referenceTerm 2 key)) := by
  rcases target with ⟨row, col, ⟨⟩⟩
  let terms (lane : Fin 128) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (lhs (row, lane, PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (rhs (lane, col, PUnit.unit)).bf)
  simp only [values, dot_zero_literal]
  refine (foldl_words (List.finRange 128) terms zero32).trans (congrArg store32 ?_)
  have padding := reference_padding key
  apply sum_rows terms _ _ _ _ _ padding.1 padding.2
  · simpa only [Fin.val_one, if_pos rfl] using termsAre 1
  · have before : (2 : Fin 128).val ≠ 1 := by decide
    have atTwo : (2 : Fin 128).val = 2 := rfl
    simpa only [atTwo, before, if_false, if_true] using termsAre 2
  · intro lane first second
    simpa only [first, second, if_false] using termsAre lane

theorem candidate_dot (rest : Algebra Word) {rows cols : Nat}
    (lhs : Values Word .real [rows, 128]) (rhs : Values Word .real [128, cols])
    (target : TileIndex [rows, cols]) (key : Fin 128)
    (termsAre : ∀ lane : Fin 128,
      FP.mul .ieeeValue (lhs (target.1, lane, PUnit.unit)).f32
        (rhs (lane, target.2.1, PUnit.unit)).f32 =
        if lane.val = 1 then candidateTerm 1 key
        else if lane.val = 2 then candidateTerm 2 key else zero32) :
    values (scalar (arithmetic rest)) .fp32 .fp32 [] lhs rhs target =
      store32 (add (candidateTerm 1 key) (candidateTerm 2 key)) := by
  rcases target with ⟨row, col, ⟨⟩⟩
  let terms (lane : Fin 128) := FP.mul .ieeeValue
    (lhs (row, lane, PUnit.unit)).f32 (rhs (lane, col, PUnit.unit)).f32
  simp only [values, dot_zero_literal]
  refine (foldl_words (List.finRange 128) terms zero32).trans (congrArg store32 ?_)
  have padding := candidate_padding key
  apply sum_rows terms _ _ _ _ _ padding.1 padding.2
  · simpa only [Fin.val_one, if_pos rfl] using termsAre 1
  · have before : (2 : Fin 128).val ≠ 1 := by decide
    have atTwo : (2 : Fin 128).val = 2 := rfl
    simpa only [atTwo, before, if_false, if_true] using termsAre 2
  · intro lane first second
    simpa only [first, second, if_false] using termsAre lane

#axiomsClean sum_rows
#axiomsClean reference_dot
#axiomsClean candidate_dot

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseOverflowReduction
