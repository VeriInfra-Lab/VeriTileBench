import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortWitness
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScatterStage
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ExpertCountStage

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (sequenceLengths routedExperts selected_routes last_routes sequenceExpertCount)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def firstIndex (last : Bool) : Int := if last then 2 else 0

def selected (row expert : Nat) : Bool :=
  (routedExperts (sigmoidRow (decide (row = 29)))).contains expert

def active (row : Nat) : Bool :=
  decide (row % 8 < sequenceLengths.getD (row / 8 % 4) 0)

def maskValue (off : Nat) : Bool :=
  selected (off / 16) (off % 16) && active (off / 16)

theorem source_top_indices (row : Nat) :
    ∀ first : Fin 512,
      first.val = row * 16 →
      Sort.sortedCount Sort.wordEq Sort.wordLt Sort.scores (first, PUnit.unit) =
        firstIndex (decide (row = 29)) := by
  intro first flat
  have rowIndex : first.val / 16 = row := by omega
  have lane : first.val % 16 = 0 := by omega
  rw [Sort.sorted_index_word]
  simp only [Sort.lastRow, rowIndex, lane]
  by_cases h : row = 29
  · simpa only [h, decide_true, firstIndex, if_true] using Sort.first_two.2.2.1
  · simpa only [h, decide_false, firstIndex, Bool.false_eq_true, if_false] using Sort.first_two.1

theorem source_second_index (row : Nat) :
    ∀ second : Fin 512,
      second.val = row * 16 + 1 →
      Sort.sortedCount Sort.wordEq Sort.wordLt Sort.scores (second, PUnit.unit) = 1 := by
  intro second flat
  have rowIndex : second.val / 16 = row := by omega
  have lane : second.val % 16 = 1 := by omega
  rw [Sort.sorted_index_word]
  simp only [Sort.lastRow, rowIndex, lane]
  by_cases h : row = 29
  · simpa only [h, decide_true] using Sort.first_two.2.2.2
  · simpa only [h, decide_false] using Sort.first_two.2.1

theorem scatter_mask (names : Scatter.Names) (s : State Word) (off : Nat) (inside : off < 512)
    (seed : ∀ i < 512, s.mem names.zeros i = Cell.mk .int 0)
    (ranked : ∀ i : Fin 512, s.mem names.sortedIndices i.val =
      Cell.mk .int (Sort.sortedCount Sort.wordEq Sort.wordLt Sort.scores (i, PUnit.unit))) :
    Scatter.total names s off 2 = if selected (off / 16) (off % 16) then 1 else 0 := by
  have row : off / 16 < 32 := by omega
  have modRow : off / 16 % 32 = off / 16 := Nat.mod_eq_of_lt row
  have seedAt : Scatter.address off off = off := by
    simp only [Scatter.address, modRow, Nat.div_add_mod']
  have h0 : Scatter.address off 0 = off / 16 * 16 := by simp [Scatter.address, modRow]
  have h1 : Scatter.address off 1 = off / 16 * 16 + 1 := by simp [Scatter.address, modRow]
  let first : Fin 512 := ⟨off / 16 * 16, by omega⟩
  let second : Fin 512 := ⟨off / 16 * 16 + 1, by omega⟩
  have firstCell : s.mem names.sortedIndices (Scatter.address off 0) =
      Cell.mk .int (firstIndex (decide (off / 16 = 29))) := by
    rw [h0]
    change s.mem names.sortedIndices first.val = _
    rw [ranked first, source_top_indices _ first rfl]
  have secondCell : s.mem names.sortedIndices (Scatter.address off 1) = Cell.mk .int 1 := by
    rw [h1]
    change s.mem names.sortedIndices second.val = _
    rw [ranked second, source_second_index _ second rfl]
  rw [Scatter.chosen_by_two names s off _ _ (by rw [seedAt]; exact seed off inside) firstCell secondCell]
  have small := Nat.mod_lt off (by decide : 0 < 16)
  by_cases last : off / 16 = 29
  all_goals
    simp only [selected, sigmoidRow, last, decide_true, decide_false, firstIndex,
      Bool.false_eq_true, if_false, if_true, selected_routes, last_routes]
    generalize off % 16 = expert at *
    interval_cases expert <;> decide +kernel

private theorem row_mask (off : Nat) (inside : off < 64) (lane : Nat) (visited : lane < 8) :
    maskValue (ExpertCount.address off lane) =
      (decide (lane < sequenceLengths.getD (off / 16) 0) &&
        selected (off / 16 * 8 + lane) (off % 16)) := by
  have sequenceSmall : off / 16 < 4 := by omega
  have address : ExpertCount.address off lane = (off / 16 * 8 + lane) * 16 + off % 16 := by
    unfold ExpertCount.address
    rw [Nat.mod_eq_of_lt sequenceSmall]
    omega
  have rowIndex : ExpertCount.address off lane / 16 = off / 16 * 8 + lane := by rw [address]; omega
  have expert : ExpertCount.address off lane % 16 = off % 16 := by rw [address]; omega
  have sequenceIndex : (off / 16 * 8 + lane) / 8 % 4 = off / 16 := by
    rw [show (off / 16 * 8 + lane) / 8 = off / 16 by omega, Nat.mod_eq_of_lt sequenceSmall]
  have laneIndex : (off / 16 * 8 + lane) % 8 = lane := by omega
  simp only [maskValue, active, rowIndex, expert, sequenceIndex, laneIndex, Bool.and_comm]

private def presentInSequence (sequence expert lane : Nat) : Bool :=
  decide (lane < sequenceLengths.getD sequence 0) && selected (sequence * 8 + lane) expert

theorem expert_count_word (names : ExpertCount.Names) (s : State Word) (off : Nat) (inside : off < 64)
    (masks : ∀ i < 512, s.mem names.source i = Cell.mk .bool (maskValue i)) :
    ExpertCount.total names s off 8 = Int.ofNat (sequenceExpertCount (off / 16) (off % 16)) := by
  let counted := presentInSequence (off / 16) (off % 16)
  have exactCount (stop : Nat) (within : stop ≤ 8) :
      ExpertCount.total names s off stop = Int.ofNat ((List.range stop).countP counted) := by
    induction stop with
    | zero => rfl
    | succ stop ih =>
      have visited : stop < 8 := by omega
      have read : ExpertCount.address off stop < 512 := by
        unfold ExpertCount.address
        omega
      rw [ExpertCount.total_succ, ih (by omega)]
      simp only [masks _ read, Cell.read_same, row_mask off inside stop visited, List.range_succ,
        List.countP_append, List.countP_cons, List.countP_nil]
      change Int.ofNat ((List.range stop).countP counted) + (if counted stop then 1 else 0) = _
      cases counted stop <;> simp
  have matchPredicate : counted = fun lane =>
      let sigmoid := if off / 16 * 8 + lane = 29 then
        VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness.lastSigmoid
      else VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness.selectedSigmoid
      decide (lane < sequenceLengths.getD (off / 16) 0) && (routedExperts sigmoid).contains (off % 16) := by
    funext lane
    by_cases last : off / 16 * 8 + lane = 29 <;> simp [counted, presentInSequence, selected, sigmoidRow, last]
  simpa only [matchPredicate, sequenceExpertCount] using exactCount 8 (Nat.le_refl _)

#axiomsClean source_top_indices
#axiomsClean source_second_index
#axiomsClean scatter_mask
#axiomsClean expert_count_word

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward.Routing
