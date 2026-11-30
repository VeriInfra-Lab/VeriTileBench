import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortWitness
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.Scatter

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SelectionReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort (sortedCount wordEq wordLt)
open CounterexampleWords

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

theorem column_fits (row lane : Nat) : Scatter.address row lane < 512 := by
  have base := Nat.mod_lt (row / 16) (by decide : 0 < 32)
  have column := Nat.mod_lt lane (by decide : 0 < 16)
  unfold Scatter.address
  omega

/-- Read the two stable indices used by the source scatter for this row. -/
theorem total_is_selected (names : Scatter.Names) (s : State Word) (offset : Fin 512)
    (zeros : ∀ j < 512, s.mem names.zeros j = Cell.mk .int 0)
    (indices : ∀ j : Fin 512, s.mem names.sortedIndices j.val =
      Cell.mk .int (sortedCount wordEq wordLt SortWitness.scores (j, PUnit.unit))) :
    Scatter.total names s offset.val 2 =
      if selected (offset.val / 16) (offset.val % 16) then 1 else 0 := by
  have fits := offset.isLt
  let row : Fin 32 := ⟨offset.val / 16, by omega⟩
  have base : offset.val / 16 % 32 = row.val := by
    exact Nat.mod_eq_of_lt row.isLt
  have address0 : Scatter.address offset.val 0 = (SortWitness.flattened row 0).val := by
    unfold Scatter.address
    rw [base]
    change row.val * 16 + 0 = 16 * row.val + 0
    omega
  have address1 : Scatter.address offset.val 1 = (SortWitness.flattened row 1).val := by
    unfold Scatter.address
    rw [base]
    change row.val * 16 + 1 = 16 * row.val + 1
    omega
  have first : s.mem names.sortedIndices (Scatter.address offset.val 0) =
      Cell.mk .int (if shifted row.val then 2 else 0) := by
    rw [address0, indices, SortWitness.first_index]
  have second : s.mem names.sortedIndices (Scatter.address offset.val 1) =
      Cell.mk .int (if shifted row.val then 3 else 1) := by
    rw [address1, indices, SortWitness.second_index]
  rw [Scatter.chosen_by_two names s offset.val _ _
    (zeros _ (column_fits _ _)) first second]
  change (if (if shifted row.val then 2 else 0 : Int) = (offset.val % 16 : Nat) ∨
      (if shifted row.val then 3 else 1 : Int) = (offset.val % 16 : Nat) then 1 else 0) =
    (if selected row.val (offset.val % 16) then 1 else 0)
  cases h : shifted row.val <;> simp [selected, h] <;> split_ifs <;> omega

theorem selected_readback (names : Scatter.Names) (M : Algebra Word) (bounds : RegionName → Nat)
    (inputZeros : 512 ≤ bounds names.zeros) (inputIndices : 512 ≤ bounds names.sortedIndices)
    (output : 512 ≤ bounds names.destination) (s : State Word)
    (zeros : ∀ j < 512, s.mem names.zeros j = Cell.mk .int 0)
    (indices : ∀ j : Fin 512, s.mem names.sortedIndices j.val =
      Cell.mk .int (sortedCount wordEq wordLt SortWitness.scores (j, PUnit.unit))) :
    ∃ t, run M (Scatter.code names) s = some t ∧
      Safety.traceSafeList M bounds (Scatter.code names) s ∧
      (∀ j : Fin 512, t.mem names.destination j.val =
        Cell.mk .int (if selected (j.val / 16) (j.val % 16) then 1 else 0)) ∧
      (∀ q i, q ≠ names.destination ∨ 512 ≤ i → t.mem q i = s.mem q i) := by
  obtain ⟨t, ran, safe, stored, frame⟩ := Scatter.execute names M bounds inputZeros inputIndices output s
  refine ⟨t, ran, safe, ?_, frame⟩
  intro j
  rw [stored j, total_is_selected names s j zeros indices]

#axiomsClean total_is_selected
#axiomsClean selected_readback

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SelectionReadback
