import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientCaseValues
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateGradientReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.StepReadback

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (candidateCoefficient)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
attribute [local irreducible] rowDivisor witnessSigmoid

private theorem candidate_gradient_from_steps (rest : Algebra Word)
    (s coefficient divided dividedAgain negated multiplied direct reduced combined backward converted : State Word)
    (link1 : coefficient = (candidateStage33 rest).finish s)
    (link2 : divided = (candidateStage34 rest).finish coefficient)
    (link3 : dividedAgain = (candidateStage35 rest).finish divided)
    (link4 : negated = (candidateStage36 rest).finish dividedAgain)
    (link5 : multiplied = (candidateStage37 rest).finish negated)
    (link6 : direct = (candidateStage38 rest).finish multiplied)
    (link7 : reduced = (candidateStage39 rest).finish direct)
    (link8 : combined = (candidateStage40 rest).finish reduced)
    (link9 : backward = (candidateStage41 rest).finish combined)
    (link10 : converted = (candidateStage42 rest).finish backward)
    (ready : GradientInputs s "candidate_vmul_6" "candidate_vsigmoid" "candidate_vadd" "candidate_vbitwise_not"
      candidateCoefficient) :
    ((candidateStage43 rest).finish converted).mem "out" 384 =
      Cell.mk .bf16 (store16 (gradientWord candidateCoefficient)) := by
  have active : s.mem "candidate_vbitwise_not" 24 = Cell.mk .bool Bool.true := by
    simpa only [active_row] using ready.active 24 (by decide)
  have divisor : s.mem "candidate_vadd" 24 = Cell.mk .real (store32 rowDivisor) :=
    by rw [rowDivisor_eq]; exact ready.normalization 24 (by decide)
  have a (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      coefficient.mem "candidate_vmul_7" i = Cell.mk .real (store32 (rowCoefficient candidateCoefficient i)) := by
    rw [link1]
    exact Gradient.candidateCoefficient_at rest 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7" s
      (by decide) i (by omega) row (candidateCoefficient (expertCount (i % 16)))
      (ready.coeff (i % 16) (Nat.mod_lt _ (by decide))) active
  have b (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      divided.mem "candidate_vdiv_4" i = Cell.mk .real (store32 (firstDivide i)) := by
    have limit : i < 512 := by omega
    have stillSig : coefficient.mem "candidate_vsigmoid" i =
        Cell.mk .real (store32 (witnessSigmoid i)) :=
      ((step_keeps_region (candidateStage33 rest) s coefficient link1
        "candidate_vsigmoid" i (of_decide_eq_true rfl))).trans (ready.sig i limit)
    have stillDivisor : coefficient.mem "candidate_vadd" (i / 16 % 32) =
        Cell.mk .real (store32 rowDivisor) := by
      rw [row_lane_index i row]
      exact ((step_keeps_region (candidateStage33 rest) s coefficient link1
        "candidate_vadd" 24 (of_decide_eq_true rfl))).trans divisor
    rw [link2]
    change (Gradient.candidateFirstDivideRun rest 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4"
      coefficient).val.mem "candidate_vdiv_4" i =
        Cell.mk .real (store32 (FP.div .ieeeValue (witnessSigmoid i) rowDivisor))
    exact Gradient.candidateFirstDivide_at rest 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4"
      coefficient (by decide) i limit (witnessSigmoid i) rowDivisor stillSig stillDivisor
  have c (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      dividedAgain.mem "candidate_vdiv_5" i = Cell.mk .real (store32 (secondDivide i)) := by
    have stillDivisor := ((step_keeps_region (candidateStage34 rest) coefficient divided link2
        "candidate_vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage33 rest) s coefficient link1
        "candidate_vadd" 24 (of_decide_eq_true rfl)))).trans divisor
    rw [link3]
    exact Gradient.candidateSecondDivide_at rest 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5"
      divided (by decide) i (by omega) (firstDivide i) rowDivisor (b i row) (by simpa only [row_lane_index i row] using stillDivisor)
  have d (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      negated.mem "candidate_vneg" i = Cell.mk .real (store32 ((rowCoefficient candidateCoefficient i).neg)) := by
    have still := ((step_keeps_region (candidateStage35 rest) divided dividedAgain link3
        "candidate_vmul_7" i (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage34 rest) coefficient divided link2
        "candidate_vmul_7" i (of_decide_eq_true rfl)))).trans (a i row)
    rw [link4]
    exact Gradient.candidateNegative_at rest 512 "candidate_vmul_7" "candidate_vneg" dividedAgain
      (by decide) i (by omega) (rowCoefficient candidateCoefficient i) still
  have e (i : Nat) (row : 384 ≤ i ∧ i < 400) :
      multiplied.mem "candidate_vmul_8" i = Cell.mk .real (store32 (negativeProduct candidateCoefficient i)) := by
    have still := ((step_keeps_region (candidateStage36 rest) dividedAgain negated link4
        "candidate_vdiv_5" i (of_decide_eq_true rfl))).trans (c i row)
    rw [link5]
    exact Gradient.candidateNegativeProduct_at rest 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8"
      negated (by decide) i (by omega) (rowCoefficient candidateCoefficient i).neg (secondDivide i) (d i row) still
  have atDirect : direct.mem "candidate_vdiv_6" 384 = Cell.mk .real (store32 (directDivide candidateCoefficient)) := by
    have stillCoeff := ((step_keeps_region (candidateStage37 rest) negated multiplied link5
        "candidate_vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage36 rest) dividedAgain negated link4
        "candidate_vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage35 rest) divided dividedAgain link3
        "candidate_vmul_7" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage34 rest) coefficient divided link2
        "candidate_vmul_7" 384 (of_decide_eq_true rfl)))))).trans (a 384 (by decide))
    have stillDivisor := ((step_keeps_region (candidateStage37 rest) negated multiplied link5
        "candidate_vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage36 rest) dividedAgain negated link4
        "candidate_vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage35 rest) divided dividedAgain link3
        "candidate_vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage34 rest) coefficient divided link2
        "candidate_vadd" 24 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage33 rest) s coefficient link1
        "candidate_vadd" 24 (of_decide_eq_true rfl))))))).trans divisor
    rw [link6]
    exact Gradient.candidateDirectDivide_at rest 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6"
      multiplied (by decide) 384 (by decide) (rowCoefficient candidateCoefficient 384) rowDivisor stillCoeff stillDivisor
  have atSum : reduced.mem "candidate_vsum_6" 24 = Cell.mk .real (store32 (orderedRowSum 24 (negativeProduct candidateCoefficient))) := by
    rw [link7]
    apply candidateGradientSum_values rest 32 "candidate_vmul_8" "candidate_vsum_6" direct
      (negativeProduct candidateCoefficient) 24 (by decide)
    intro lane
    have row : 384 ≤ 24 * 16 + lane.val ∧ 24 * 16 + lane.val < 400 := by
      have valid := lane.isLt
      omega
    exact ((step_keeps_region (candidateStage38 rest) multiplied direct link6
        "candidate_vmul_8" _ (of_decide_eq_true rfl))).trans (e _ row)
  have atCombined : combined.mem "candidate_vadd_1" 384 = Cell.mk .real (store32 (combinedGradient candidateCoefficient)) := by
    rw [link8]
    exact Gradient.candidateCombine_at rest 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1"
      reduced (by decide) 384 (by decide) (directDivide candidateCoefficient)
      (orderedRowSum 24 (negativeProduct candidateCoefficient))
      (((step_keeps_region (candidateStage39 rest) direct reduced link7
        "candidate_vdiv_6" 384 (of_decide_eq_true rfl))).trans atDirect) atSum
  have keptSigmoid : combined.mem "candidate_vsigmoid" 384 = Cell.mk .real (store32 (witnessSigmoid 384)) :=
    ((step_keeps_region (candidateStage40 rest) reduced combined link8
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage39 rest) direct reduced link7
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage38 rest) multiplied direct link6
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage37 rest) negated multiplied link5
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage36 rest) dividedAgain negated link4
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage35 rest) divided dividedAgain link3
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage34 rest) coefficient divided link2
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)).trans ((step_keeps_region (candidateStage33 rest) s coefficient link1
        "candidate_vsigmoid" 384 (of_decide_eq_true rfl)))))))))).trans (ready.sig 384 (by decide))
  have atBackward : backward.mem "candidate_vsigmoid_backward" 384 = Cell.mk .real (store32 (sigmoidDerivative candidateCoefficient)) := by
    rw [link9]
    exact Gradient.candidateSigmoidBackward_at rest 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward"
      combined (by decide) 384 (by decide) (combinedGradient candidateCoefficient) (witnessSigmoid 384) atCombined keptSigmoid
  have atConverted : converted.mem "candidate_vto_copy_3" 384 =
      Cell.mk .bf16 (store16 (gradientWord candidateCoefficient)) := by
    rw [link10]
    exact Gradient.candidateNarrow_at rest 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3"
      backward (by decide) 384 (by decide) (sigmoidDerivative candidateCoefficient) atBackward
  exact candidatePublish_value rest 512 "candidate_vto_copy_3" "out" converted
    (by decide) 384 (by decide) (gradientWord candidateCoefficient) atConverted

theorem candidate_gradient (rest : Algebra Word) (s : State Word)
    (ready : GradientInputs s "candidate_vmul_6" "candidate_vsigmoid" "candidate_vadd" "candidate_vbitwise_not"
      candidateCoefficient) :
    (execute (candidateGradientSteps rest) s).mem "out" 384 =
      Cell.mk .bf16 (store16 (gradientWord candidateCoefficient)) := by
  let coefficient : State Word := (candidateStage33 rest).finish s
  let divided : State Word := (candidateStage34 rest).finish coefficient
  let dividedAgain : State Word := (candidateStage35 rest).finish divided
  let negated : State Word := (candidateStage36 rest).finish dividedAgain
  let multiplied : State Word := (candidateStage37 rest).finish negated
  let direct : State Word := (candidateStage38 rest).finish multiplied
  let reduced : State Word := (candidateStage39 rest).finish direct
  let combined : State Word := (candidateStage40 rest).finish reduced
  let backward : State Word := (candidateStage41 rest).finish combined
  let converted : State Word := (candidateStage42 rest).finish backward
  have finished : execute (candidateGradientSteps rest) s =
      (candidateStage43 rest).finish converted := by
    unfold candidateGradientSteps
    simp only [execute]
    dsimp only [converted, backward, combined, reduced, direct, multiplied, negated,
      dividedAgain, divided, coefficient]
  have observed : ((candidateStage43 rest).finish converted).mem "out" 384 = _ :=
    candidate_gradient_from_steps rest s coefficient divided dividedAgain negated multiplied direct reduced
      combined backward converted rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ready
  exact (congrArg (fun (state : State Word) => state.mem "out" 384) finished).trans observed

#axiomsClean candidate_gradient

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
