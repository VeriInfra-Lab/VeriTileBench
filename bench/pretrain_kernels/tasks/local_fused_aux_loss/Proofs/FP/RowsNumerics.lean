import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Model
import Mathlib.Data.Fin.Fin2

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

def one : Carrier := .word32 (FP.Value.ofBits .fp32 0x3f800000)
def high : Carrier := .word32 (FP.Value.ofBits .fp32 0x4b800000)
def low : Carrier := .word32 (FP.Value.ofBits .fp32 0xcb800000)

theorem add32_zero_zero : add32 zero zero = zero := by decide +kernel
theorem add32_zero_one : add32 zero one = one := by decide +kernel
theorem add32_one_zero : add32 one zero = one := by decide +kernel
theorem add32_zero_high : add32 zero high = high := by decide +kernel
theorem add32_high_one : add32 high one = high := by decide +kernel
theorem add32_high_low : add32 high low = zero := by decide +kernel
theorem mul32_zero_zero : mul32 zero zero = zero := by decide +kernel
theorem mul32_zero_one : mul32 zero one = zero := by decide +kernel
theorem mul32_one_one : mul32 one one = one := by decide +kernel

theorem fold_fixed {ι α : Type} (xs : List ι) (f : α → ι → α) (a : α)
    (h : ∀ i ∈ xs, f a i = a) : xs.foldl f a = a := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, h head (by simp)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem first_late (row col : Nat) (late : 3 ≤ row) : first row col = zero := by
  have h0 : row ≠ 0 := by omega
  have h1 : row ≠ 1 := by omega
  have h2 : row ≠ 2 := by omega
  simp [first, h0, h1, h2]

theorem ordered_column (tail col : Nat) :
    (List.finRange (tail+3)).foldl (fun acc (i : Fin (tail+3)) => add32 acc (first i.val col)) zero = zero := by
  by_cases firstCol : col = 0
  · subst col
    rw [List.finRange_succ_eq_map (tail+2), List.finRange_succ_eq_map (tail+1), List.finRange_succ_eq_map tail]
    simp only [List.map_cons, List.foldl_cons]
    change ((((List.finRange tail).map Fin.succ).map Fin.succ).map Fin.succ).foldl
      (fun acc i => add32 acc (first i.val 0)) (add32 (add32 (add32 zero high) one) low) = zero
    rw [add32_zero_high, add32_high_one, add32_high_low]
    apply fold_fixed
    intro i member
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
    obtain ⟨k, hk, hkj⟩ := List.mem_map.mp hj
    obtain ⟨l, _, hlk⟩ := List.mem_map.mp hk
    rw [← hkj, ← hlk]
    rw [first_late _ _ (by simp), add32_zero_zero]
  · apply fold_fixed
    intro i _
    simp [first, firstCol, add32_zero_zero]

theorem apply_weight_zero (col : Nat) : mul32 zero (weight col) = zero := by
  by_cases h : col = 0
  · simpa [weight, h, one] using mul32_zero_one
  · simpa [weight, h] using mul32_zero_zero

theorem apply_weight_own (col : Nat) : mul32 (weight col) (weight col) = weight col := by
  by_cases h : col = 0
  · simpa [weight, h, one] using mul32_one_one
  · simpa [weight, h] using mul32_zero_zero

theorem ordered_weights (cols : Nat) :
    (List.finRange (cols+1)).foldl (fun (acc : Carrier) (i : Fin (cols+1)) => add32 acc (weight i.val)) zero = one := by
  rw [List.finRange_succ_eq_map cols, List.foldl_cons]
  change ((List.finRange cols).map Fin.succ).foldl
    (fun acc i => add32 acc (weight i.val)) (add32 zero one) = one
  rw [add32_zero_one]
  apply fold_fixed
  intro i member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  simp [weight, add32_one_zero]

#axiomsClean add32_zero_zero
#axiomsClean add32_zero_one
#axiomsClean add32_one_zero
#axiomsClean add32_zero_high
#axiomsClean add32_high_one
#axiomsClean add32_high_low
#axiomsClean mul32_zero_zero
#axiomsClean mul32_zero_one
#axiomsClean mul32_one_one
#axiomsClean fold_fixed
#axiomsClean first_late
#axiomsClean ordered_column
#axiomsClean apply_weight_zero
#axiomsClean apply_weight_own
#axiomsClean ordered_weights
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
