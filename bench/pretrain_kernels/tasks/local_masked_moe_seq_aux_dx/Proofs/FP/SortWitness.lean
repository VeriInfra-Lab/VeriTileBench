import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.RoutingWords
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortModel

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (readIndex)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6800000

def laneOf (index : Nat) : Fin 16 :=
  ⟨index % 16, Nat.mod_lt _ (by decide)⟩

def lastRow (offset : Nat) : Bool := decide (offset / 16 = 29)

def scores : Clean Word := fun off => store32 (scoreAt (lastRow off.val) (laneOf off.val))

private theorem clean_score (off : Fin 512) (lane : Nat) :
    cleanCell scores off.val lane = store32 (scoreAt (lastRow off.val) (laneOf lane)) := by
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
  simp only [cleanCell, scores, lastRow, laneOf, rowIndex, colIndex]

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
      rankAtRow (lastRow offset.val) expert stop := by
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
      cutAtRow (lastRow offset.val) (offset.val % 16) stop := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    rw [cut_succ]
    have selectors : (fun expert : Fin 16 =>
        selectedRanks (computeRank wordEq wordLt scores 16) (offset, (expert, PUnit.unit)) &&
          decide (stop < expert.val)) =
      fun expert : Fin 16 => decide (rankAtRow (lastRow offset.val) expert 16 = Int.ofNat (offset.val % 16)) &&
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
      cutAtRow (lastRow offset.val) (offset.val % 16) 16 :=
  cut_at offset 16

theorem first_two :
    cutAtRow Bool.false 0 16 = 0 ∧ cutAtRow Bool.false 1 16 = 1 ∧
    cutAtRow Bool.true 0 16 = 2 ∧ cutAtRow Bool.true 1 16 = 1 := by
  decide +kernel

#axiomsClean sorted_index_word
#axiomsClean first_two

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
