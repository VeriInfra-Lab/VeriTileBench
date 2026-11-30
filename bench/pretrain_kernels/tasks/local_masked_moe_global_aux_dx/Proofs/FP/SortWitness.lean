import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleWords
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortModel

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
open CounterexampleWords
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (readIndex)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6800000

def laneOf (index : Nat) : Fin 16 :=
  ⟨index % 16, Nat.mod_lt _ (by decide)⟩

def shiftedRow (offset : Nat) : Bool := shifted (offset / 16)

def representative (moved : Bool) : Nat := if moved then 4 else 0

theorem shifted_representative (moved : Bool) : shifted (representative moved) = moved := by
  cases moved <;> rfl

theorem sigmoid_pattern (row lane : Nat) :
    sigmoid row lane = sigmoid (representative (shifted row)) lane := by
  unfold sigmoid sigmoidBits
  rw [shifted_representative]

def scoreAt (moved : Bool) (expert : Fin 16) : F32 :=
  let values := sigmoid (representative moved)
  FP.div .ieeeValue (values expert.val)
    (FP.add .ieeeValue (sum16 values) (fp32 (1 / 100000000000000000000)))

def scores : Clean Word := fun off => store32 (scoreAt (shiftedRow off.val) (laneOf off.val))

private theorem clean_score (off : Fin 512) (lane : Nat) :
    cleanCell scores off.val lane = store32 (scoreAt (shiftedRow off.val) (laneOf lane)) := by
  have within := off.isLt
  have baseRow : off.val / 16 % 32 = off.val / 16 := by
    apply Nat.mod_eq_of_lt
    omega
  have laneSmall := (laneOf lane).isLt
  have rowIndex : readIndex 16 32 off.val lane / 16 = off.val / 16 := by
    unfold readIndex
    rw [baseRow]
    have := Nat.mod_lt lane (by decide : 0 < 16)
    omega
  have colIndex : readIndex 16 32 off.val lane % 16 = lane % 16 := by
    unfold readIndex
    omega
  simp only [cleanCell, scores, shiftedRow, laneOf, rowIndex, colIndex]

private def rankIncrement (last : Bool) (expert : Fin 16) (other : Nat) : Int :=
  let a := store32 (scoreAt last (laneOf other))
  let b := store32 (scoreAt last expert)
  let aNaN := !(wordEq a a)
  let bNaN := !(wordEq b b)
  let better := (aNaN && !bNaN) || ((!aNaN && !bNaN) && wordLt b a)
  let tied := (aNaN && bNaN) || wordEq a b
  if better || (tied && decide (other < expert.val)) then 1 else 0

def rankAtRow (last : Bool) (expert : Fin 16) (stop : Nat) : Int :=
  (List.range stop).foldl (fun rank other => rank + rankIncrement last expert other) 0

private theorem rank_at (offset : Fin 512) (expert : Fin 16) (stop : Nat) :
    computeRank wordEq wordLt scores stop (offset, (expert, PUnit.unit)) =
      rankAtRow (shiftedRow offset.val) expert stop := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    rw [rank_succ]
    simp only [advanceRank, ih, clean_score, rankAtRow, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have lane : laneOf expert.val = expert := Fin.ext (Nat.mod_eq_of_lt expert.isLt)
    rw [lane]
    rfl

private def cutIncrement (last : Bool) (target cutoff : Nat) : Int :=
  Int.ofNat (TileShape.boolCount32 fun expert : Fin 16 =>
    decide (rankAtRow last expert 16 = Int.ofNat target) && decide (cutoff < expert.val))

def cutAtRow (last : Bool) (target stop : Nat) : Int :=
  (List.range stop).foldl (fun count cutoff => count + cutIncrement last target cutoff) 0

private theorem cut_at (offset : Fin 512) (stop : Nat) :
    computeCut (selectedRanks (computeRank wordEq wordLt scores 16)) stop (offset, PUnit.unit) =
      cutAtRow (shiftedRow offset.val) (offset.val % 16) stop := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    rw [cut_succ]
    have selectors : (fun expert : Fin 16 =>
        selectedRanks (computeRank wordEq wordLt scores 16) (offset, (expert, PUnit.unit)) &&
          decide (stop < expert.val)) =
      fun expert : Fin 16 => decide (rankAtRow (shiftedRow offset.val) expert 16 = Int.ofNat (offset.val % 16)) &&
        decide (stop < expert.val) := by
      funext expert
      exact congrArg (fun rank : Int =>
        decide (rank = Int.ofNat (offset.val % 16)) && decide (stop < expert.val)) (rank_at offset expert 16)
    change computeCut (selectedRanks (computeRank wordEq wordLt scores 16)) stop (offset, PUnit.unit) +
      Int.ofNat (TileShape.boolCount32 (fun expert : Fin 16 =>
        selectedRanks (computeRank wordEq wordLt scores 16) (offset, (expert, PUnit.unit)) &&
        decide (stop < expert.val))) = _
    rw [ih, selectors]
    simp only [cutAtRow, cutIncrement, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

theorem sorted_index_word (offset : Fin 512) :
    sortedCount wordEq wordLt scores (offset, PUnit.unit) =
      cutAtRow (shiftedRow offset.val) (offset.val % 16) 16 :=
  cut_at offset 16

theorem first_two :
    cutAtRow Bool.false 0 16 = 0 ∧ cutAtRow Bool.false 1 16 = 1 ∧
    cutAtRow Bool.true 0 16 = 2 ∧ cutAtRow Bool.true 1 16 = 3 := by
  decide +kernel

def flattened (row : Fin 32) (expert : Fin 16) : Fin 512 :=
  ⟨16 * row.val + expert.val, by
    have rows := row.isLt
    have experts := expert.isLt
    omega⟩

theorem index_at (row : Fin 32) (expert : Fin 16) :
    sortedCount wordEq wordLt scores (flattened row expert, PUnit.unit) =
      cutAtRow (shifted row.val) expert.val 16 := by
  rw [sorted_index_word]
  unfold shiftedRow
  have rowNumber : (flattened row expert).val / 16 = row.val := by
    have expertBound := expert.isLt
    change (16 * row.val + expert.val) / 16 = row.val
    omega
  have expertNumber : (flattened row expert).val % 16 = expert.val := by
    have expertBound := expert.isLt
    change (16 * row.val + expert.val) % 16 = expert.val
    omega
  rw [rowNumber, expertNumber]

theorem first_index (row : Fin 32) :
    sortedCount wordEq wordLt scores (flattened row 0, PUnit.unit) =
      (if shifted row.val then 2 else 0) := by
  rw [index_at]
  cases h : shifted row.val
  · exact first_two.1
  · exact first_two.2.2.1

theorem second_index (row : Fin 32) :
    sortedCount wordEq wordLt scores (flattened row 1, PUnit.unit) =
      (if shifted row.val then 3 else 1) := by
  rw [index_at]
  cases h : shifted row.val
  · exact first_two.2.1
  · exact first_two.2.2.2

#axiomsClean sigmoid_pattern
#axiomsClean sorted_index_word
#axiomsClean first_two
#axiomsClean first_index
#axiomsClean second_index

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortWitness
