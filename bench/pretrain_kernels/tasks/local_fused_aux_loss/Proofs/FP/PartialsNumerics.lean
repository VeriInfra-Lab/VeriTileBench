import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Partials
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.OriginalNumerics

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 7000000

theorem rowFold_late (rest : Algebra Carrier) (q : Rat) (rows cols cur : Nat) (s : State Carrier)
    (data : WitnessInputs rows cols s) (late : 3 ≤ cur) (a : Values Carrier .real [cols])
    (stable : ∀ i, add32 (a i) zero = a i) :
    rowFold (model rest q) rows cols cur s.mem a = a := by
  rw [rowFold.eq_1]
  by_cases inside : cur < rows
  · rw [if_pos inside]
    have same : accumRow (model rest q) cols cur s.mem a = a := by
      funext i
      change add32 (a i) (Cell.read .real (s.mem "input0" (cur*cols+i.1.val))) = a i
      rw [data.matrix (⟨cur,inside⟩ : Fin rows) i.1, first_late _ _ late]
      exact stable i
    rw [same]
    exact rowFold_late rest q rows cols (cur+2) s data (by omega) a stable
  · rw [if_neg inside]
termination_by rows-cur
decreasing_by omega

def evenFirst {cols : Nat} : Values Carrier .real [cols] :=
  fun i => if i.1.val = 0 then high else zero

theorem even_row_sum (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) :
    rowFold (model rest q) (tail+3) cols 0 s.mem (fun _ => zero) = (fun _ => zero) := by
  have h0 : 0 < tail+3 := by omega
  have h2 : 2 < tail+3 := by omega
  rw [rowFold.eq_1, if_pos h0]
  have firstRow : accumRow (model rest q) cols 0 s.mem (fun _ => zero) = evenFirst := by
    funext i
    change add32 zero (Cell.read .real (s.mem "input0" (0*cols + i.1.val))) = evenFirst i
    rw [data.matrix (⟨0,h0⟩ : Fin (tail+3)) i.1]
    by_cases column : i.1.val = 0
    · simpa [first, evenFirst, column, high] using add32_zero_high
    · simpa [first, evenFirst, column] using add32_zero_zero
  rw [firstRow]
  change rowFold (model rest q) (tail+3) cols 2 s.mem evenFirst = _
  rw [rowFold.eq_1, if_pos h2]
  have secondRow : accumRow (model rest q) cols 2 s.mem evenFirst = (fun _ => zero) := by
    funext i
    change add32 (evenFirst i) (Cell.read .real (s.mem "input0" (2*cols+i.1.val))) = zero
    rw [data.matrix (⟨2,h2⟩ : Fin (tail+3)) i.1]
    by_cases column : i.1.val = 0
    · simpa [first, evenFirst, column, low] using add32_high_low
    · simpa [first, evenFirst, column] using add32_zero_zero
  rw [secondRow]
  exact rowFold_late rest q (tail+3) cols 4 s data (by decide) _ (fun _ => add32_zero_zero)

theorem odd_row_sum (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) :
    rowFold (model rest q) (tail+3) cols 1 s.mem (fun _ => zero) = (fun i => weight i.1.val) := by
  have h1 : 1 < tail+3 := by omega
  rw [rowFold.eq_1, if_pos h1]
  have firstRow : accumRow (model rest q) cols 1 s.mem (fun _ => zero) = (fun i => weight i.1.val) := by
    funext i
    change add32 zero (Cell.read .real (s.mem "input0" (1*cols+i.1.val))) = weight i.1.val
    rw [data.matrix (⟨1,h1⟩ : Fin (tail+3)) i.1]
    by_cases column : i.1.val = 0
    · simpa [first, weight, column, one] using add32_zero_one
    · simpa [first, weight, column] using add32_zero_zero
  rw [firstRow]
  apply rowFold_late rest q _ _ 3 s data (by decide)
  intro i
  by_cases column : i.1.val = 0
  · simpa [weight, column, one] using add32_one_zero
  · simpa [weight, column] using add32_zero_zero

theorem partial_zero (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) cols s) (law : ScaleLaw q) :
    partialCell (model rest q) (tail+3) cols 0 (q : ℝ) s = Cell.mk .real zero := by
  have literal := (literal_zero rest q .real).2
  simp only [partialCell, show (0 : Nat) < 2 by decide, ↓reduceIte, literal, even_row_sum rest q tail cols s data,
    partialScalar, literal_scale rest q law.nonzeroReal]
  change Cell.mk .real (mul32 ((List.finRange cols).foldl
    (fun acc i => add32 acc (mul32 zero (Cell.read .real (s.mem "input1" i.val)))) zero) (scaleWord q)) = _
  simp only [data.weights, apply_weight_zero, all_zero_sum, law.scaleZero]

theorem partial_one (rest : Algebra Carrier) (q : Rat) (tail cols : Nat) (s : State Carrier)
    (data : WitnessInputs (tail+3) (cols+1) s) (law : ScaleLaw q) :
    partialCell (model rest q) (tail+3) (cols+1) 1 (q : ℝ) s = Cell.mk .real (scaleWord q) := by
  have literal := (literal_zero rest q .real).2
  simp only [partialCell, show (1 : Nat) < 2 by decide, ↓reduceIte, literal, odd_row_sum rest q tail (cols+1) s data,
    partialScalar, literal_scale rest q law.nonzeroReal]
  change Cell.mk .real (mul32 ((List.finRange (cols+1)).foldl
    (fun acc i => add32 acc (mul32 (weight i.val) (Cell.read .real (s.mem "input1" i.val)))) zero) (scaleWord q)) = _
  simp only [data.weights, apply_weight_own, ordered_weights, law.scaleOne]

#axiomsClean rowFold_late
#axiomsClean even_row_sum
#axiomsClean odd_row_sum
#axiomsClean partial_zero
#axiomsClean partial_one
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
