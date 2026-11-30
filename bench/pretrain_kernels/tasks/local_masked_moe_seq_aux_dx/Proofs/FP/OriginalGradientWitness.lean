import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientCaseValues
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalGradientReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.StepReadback

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (originalCoefficient)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
attribute [local irreducible] rowDivisor witnessSigmoid

private theorem original_gradient_from_steps (rest : Algebra Word)
    (s coefficient divided dividedAgain negated multiplied direct reduced combined backward converted : State Word)
    (link1 : coefficient = (originalStage35 rest).finish s)
    (link2 : divided = (originalStage36 rest).finish coefficient)
    (link3 : dividedAgain = (originalStage37 rest).finish divided)
    (link4 : negated = (originalStage38 rest).finish dividedAgain)
    (link5 : multiplied = (originalStage39 rest).finish negated)
    (link6 : direct = (originalStage40 rest).finish multiplied)
    (link7 : reduced = (originalStage41 rest).finish direct)
    (link8 : combined = (originalStage42 rest).finish reduced)
    (link9 : backward = (originalStage43 rest).finish combined)
    (link10 : converted = (originalStage44 rest).finish backward)
    (ready : GradientInputs s "vmul_6" "vsigmoid" "vadd" "vbitwise_not"
      originalCoefficient) :
    ((originalStage45 rest).finish converted).mem "out" 384 =
      Cell.mk .bf16 (store16 (gradientWord originalCoefficient)) := by
  have active : s.mem "vbitwise_not" 24 = Cell.mk .bool Bool.true := by
    simpa only [active_row] using ready.active 24 (by decide)
  have divisor : s.mem "vadd" 24 = Cell.mk .real (store32 rowDivisor) :=
    by rw [rowDivisor_eq]; exact ready.normalization 24 (by decide)
  have a (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      coefficient.mem "vmul_7" i = Cell.mk .real (store32 (rowCoefficient originalCoefficient i)) := by
    rw [link1]
    exact Gradient.originalCoefficient_at rest 512 "vmul_6" "vbitwise_not" "vmul_7" s
      (by decide) i (by omega) row (originalCoefficient (expertCount (i % 16)))
      (ready.coeff (i % 16) (Nat.mod_lt _ (by decide))) active
  have b (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      divided.mem "vdiv_4" i = Cell.mk .real (store32 (firstDivide i)) := by
    have limit : i < 512 := by omega
    have stillSig : coefficient.mem "vsigmoid" i =
        Cell.mk .real (store32 (witnessSigmoid i)) :=
      ((step_keeps_region (originalStage35 rest) s coefficient link1
        "vsigmoid" i (of_decide_eq_true rfl))).trans (ready.sig i limit)
    have stillDivisor : coefficient.mem "vadd" (i / 16 % 32) =
        Cell.mk .real (store32 rowDivisor) := by
      rw [row_lane_index i row]
      exact ((step_keeps_region (originalStage35 rest) s coefficient link1
        "vadd" 24 (of_decide_eq_true rfl))).trans divisor
    rw [link2]
    change (Gradient.originalFirstDivideRun rest 512 "vsigmoid" "vadd" "vdiv_4"
      coefficient).val.mem "vdiv_4" i =
        Cell.mk .real (store32 (FP.div .ieeeValue (witnessSigmoid i) rowDivisor))
    exact Gradient.originalFirstDivide_at rest 512 "vsigmoid" "vadd" "vdiv_4"
      coefficient (by decide) i limit (witnessSigmoid i) rowDivisor stillSig stillDivisor
  have c (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      dividedAgain.mem "vdiv_5" i = Cell.mk .real (store32 (secondDivide i)) := by
    have stillDivisor := ((step_keeps_region (originalStage36 rest) coefficient divided link2
        "vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage35 rest) s coefficient link1
        "vadd" 24 (of_decide_eq_true rfl)))).trans divisor
    rw [link3]
    exact Gradient.originalSecondDivide_at rest 512 "vdiv_4" "vadd" "vdiv_5"
      divided (by decide) i (by omega) (firstDivide i) rowDivisor (b i row) (by simpa only [row_lane_index i row] using stillDivisor)
  have d (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      negated.mem "vneg" i = Cell.mk .real (store32 ((rowCoefficient originalCoefficient i).neg)) := by
    have still := ((step_keeps_region (originalStage37 rest) divided dividedAgain link3
        "vmul_7" i (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage36 rest) coefficient divided link2
        "vmul_7" i (of_decide_eq_true rfl)))).trans (a i row)
    rw [link4]
    exact Gradient.originalNegative_at rest 512 "vmul_7" "vneg" dividedAgain
      (by decide) i (by omega) (rowCoefficient originalCoefficient i) still
  have e (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      multiplied.mem "vmul_8" i = Cell.mk .real (store32 (negativeProduct originalCoefficient i)) := by
    have still := ((step_keeps_region (originalStage38 rest) dividedAgain negated link4
        "vdiv_5" i (of_decide_eq_true rfl))).trans (c i row)
    rw [link5]
    exact Gradient.originalNegativeProduct_at rest 512 "vneg" "vdiv_5" "vmul_8"
      negated (by decide) i (by omega) (rowCoefficient originalCoefficient i).neg (secondDivide i) (d i row) still
  have atDirect : direct.mem "vdiv_6" 384 = Cell.mk .real (store32 (directDivide originalCoefficient)) := by
    have stillCoeff := ((step_keeps_region (originalStage39 rest) negated multiplied link5
        "vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage38 rest) dividedAgain negated link4
        "vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage37 rest) divided dividedAgain link3
        "vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage36 rest) coefficient divided link2
        "vmul_7" 384 (of_decide_eq_true rfl)))))).trans (a 384 (by decide))
    have stillDivisor := ((step_keeps_region (originalStage39 rest) negated multiplied link5
        "vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage38 rest) dividedAgain negated link4
        "vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage37 rest) divided dividedAgain link3
        "vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage36 rest) coefficient divided link2
        "vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage35 rest) s coefficient link1
        "vadd" 24 (of_decide_eq_true rfl))))))).trans divisor
    rw [link6]
    exact Gradient.originalDirectDivide_at rest 512 "vmul_7" "vadd" "vdiv_6"
      multiplied (by decide) 384 (by decide) (rowCoefficient originalCoefficient 384) rowDivisor stillCoeff stillDivisor
  have atSum : reduced.mem "vsum_6" 24 = Cell.mk .real (store32 (orderedRowSum 24 (negativeProduct originalCoefficient))) := by
    rw [link7]
    apply originalGradientSum_values rest 32 "vmul_8" "vsum_6" direct
      (negativeProduct originalCoefficient) 24 (by decide)
    intro lane
    have row : 384 ≤ 24 * 16 + lane.val ∧ 24 * 16 + lane.val < 400 := by
      have valid := lane.isLt
      omega
    exact ((step_keeps_region (originalStage40 rest) multiplied direct link6
        "vmul_8" _ (of_decide_eq_true rfl))).trans (e _ row)
  have atCombined : combined.mem "vadd_1" 384 = Cell.mk .real (store32 (combinedGradient originalCoefficient)) := by
    rw [link8]
    exact Gradient.originalCombine_at rest 512 "vdiv_6" "vsum_6" "vadd_1"
      reduced (by decide) 384 (by decide) (directDivide originalCoefficient)
      (orderedRowSum 24 (negativeProduct originalCoefficient))
      (((step_keeps_region (originalStage41 rest) direct reduced link7
        "vdiv_6" 384 (of_decide_eq_true rfl))).trans atDirect) atSum
  have keptSigmoid : combined.mem "vsigmoid" 384 = Cell.mk .real (store32 (witnessSigmoid 384)) :=
    ((step_keeps_region (originalStage42 rest) reduced combined link8
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage41 rest) direct reduced link7
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage40 rest) multiplied direct link6
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage39 rest) negated multiplied link5
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage38 rest) dividedAgain negated link4
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage37 rest) divided dividedAgain link3
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage36 rest) coefficient divided link2
        "vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (originalStage35 rest) s coefficient link1
        "vsigmoid" 384 (of_decide_eq_true rfl)))))))))).trans (ready.sig 384 (by decide))
  have atBackward : backward.mem "vsigmoid_backward" 384 = Cell.mk .real (store32 (sigmoidDerivative originalCoefficient)) := by
    rw [link9]
    exact Gradient.originalSigmoidBackward_at rest 512 "vadd_1" "vsigmoid" "vsigmoid_backward"
      combined (by decide) 384 (by decide) (combinedGradient originalCoefficient) (witnessSigmoid 384) atCombined keptSigmoid
  have atConverted : converted.mem "vto_copy_5" 384 =
      Cell.mk .bf16 (store16 (gradientWord originalCoefficient)) := by
    rw [link10]
    exact Gradient.originalNarrow_at rest 512 "vsigmoid_backward" "vto_copy_5"
      backward (by decide) 384 (by decide) (sigmoidDerivative originalCoefficient) atBackward
  exact originalPublish_value rest 512 "vto_copy_5" "out" converted
    (by decide) 384 (by decide) (gradientWord originalCoefficient) atConverted

theorem original_gradient (rest : Algebra Word) (s : State Word)
    (ready : GradientInputs s "vmul_6" "vsigmoid" "vadd" "vbitwise_not"
      originalCoefficient) :
    (execute (originalGradientSteps rest) s).mem "out" 384 =
      Cell.mk .bf16 (store16 (gradientWord originalCoefficient)) := by
  let coefficient : State Word := (originalStage35 rest).finish s
  let divided : State Word := (originalStage36 rest).finish coefficient
  let dividedAgain : State Word := (originalStage37 rest).finish divided
  let negated : State Word := (originalStage38 rest).finish dividedAgain
  let multiplied : State Word := (originalStage39 rest).finish negated
  let direct : State Word := (originalStage40 rest).finish multiplied
  let reduced : State Word := (originalStage41 rest).finish direct
  let combined : State Word := (originalStage42 rest).finish reduced
  let backward : State Word := (originalStage43 rest).finish combined
  let converted : State Word := (originalStage44 rest).finish backward
  have finished : execute (originalGradientSteps rest) s =
      (originalStage45 rest).finish converted := by
    unfold originalGradientSteps
    simp only [execute]
    dsimp only [converted, backward, combined, reduced, direct, multiplied, negated,
      dividedAgain, divided, coefficient]
  have observed : ((originalStage45 rest).finish converted).mem "out" 384 = _ :=
    original_gradient_from_steps rest s coefficient divided dividedAgain negated multiplied direct reduced
      combined backward converted rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ready
  exact (congrArg (fun (state : State Word) => state.mem "out" 384) finished).trans observed

#axiomsClean original_gradient

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
