import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CountValues
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScaleReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.WeightReadback
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailOriginalScale
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailOriginalLoss
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailCandidateLoss

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (originalCoefficient candidateCoefficient roundNormal roundedCount)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem squared_scale : Scale.squaredSix.f32 =
    FP.round .fp32 .ieeeValue
      (roundNormal (-52) (roundNormal (-52) (roundNormal (-55) (1 / 6) * 8) *
        roundNormal (-52) (roundNormal (-55) (1 / 6) * 8))) := by
  decide +kernel

theorem original_decimal_scaling (rest : Algebra Word) (s : State Word)
    (total : s.mem "vsum_3" 3 = Cell.mk .int 12) :
    (execute (originalScaleSteps rest) s).mem "vto_copy_4" 3 = Cell.mk .real Scale.squaredSix := by
  let a := (originalStage19 rest).finish s
  let b := (originalStage20 rest).finish a
  let c := (originalStage21 rest).finish b
  let d := (originalStage22 rest).finish c
  let e := (originalStage23 rest).finish d
  let f := (originalStage24 rest).finish e
  have ha : a.mem "vto_copy_3" 3 = Cell.mk .real (integerWord 12) :=
    Scale.toBinary64_at rest 4 _ _ s 3 (by decide) 12 total
  have hb : b.mem "vdiv_1" 3 = Cell.mk .real (integerWord 6) :=
    Scale.halveCount_at rest 4 _ _ a 3 (by decide) ha
  have hc : c.mem "vclamp_min" 3 = Cell.mk .real (integerWord 6) :=
    Scale.clampCount_at rest 4 _ _ b 3 (by decide) hb
  have hd : d.mem "vreciprocal" 3 = Cell.mk .real Scale.inverseSix :=
    Scale.reciprocal_at rest 4 _ _ c 3 (by decide) hc
  have he : e.mem "vmul_1" 3 = Cell.mk .real Scale.scaledSix :=
    Scale.scaleReciprocal_at rest 4 _ _ d 3 (by decide) hd
  have hf : f.mem "vpow_1" 3 = Cell.mk .real Scale.squaredSix :=
    Scale.squareReciprocal_at rest 4 _ _ e 3 (by decide) he
  exact Scale.narrowScale_at rest 4 "vpow_1" "vto_copy_4" f 3 (by decide) _ hf

theorem original_coefficients (rest : Algebra Word) (s : State Word)
    (total : s.mem "vsum_3" 3 = Cell.mk .int 12)
    (counts : ∀ lane < 16, s.mem "vsum_2" (48 + lane) =
      Cell.mk .int (Int.ofNat (expertCount lane))) :
    ∀ lane < 16, (execute (originalLossSteps rest) (execute (originalScaleSteps rest) s)).mem
      "vmul_6" (48 + lane) = Cell.mk .real (store32 (originalCoefficient (expertCount lane))) := by
  intro lane inside
  let offset := 48 + lane
  have valid : offset < 64 := by dsimp [offset]; omega
  have group : offset / 16 % 4 = 3 := by dsimp [offset]; omega
  have index : offset / 16 % 4 * 16 + offset % 16 = offset := by
    dsimp [offset]
    omega
  let scale := execute (originalScaleSteps rest) s
  let product := (originalStage26 rest).finish scale
  let forward := [originalStage27 rest, originalStage28 rest, originalStage29 rest,
    originalStage30 rest, originalStage31 rest]
  let afterLoss := execute forward product
  let divided := (originalStage32 rest).finish afterLoss
  let weighted := (originalStage33 rest).finish divided
  let timesSquare := FP.mul .ieeeValue (integerWord (Int.ofNat (expertCount lane))).f32 Scale.squaredSix.f32
  let perBatch := FP.div .ieeeValue (integerWord 1).f32 (integerWord 4).f32
  let factor := FP.mul .ieeeValue perBatch (FP.round .fp32 .ieeeValue (13 / 800))
  have oldCount : scale.mem "vsum_2" offset = Cell.mk .int (Int.ofNat (expertCount lane)) :=
    (preserve (originalScaleSteps rest) s "vsum_2" offset (of_decide_eq_true rfl)).trans (counts lane inside)
  have atProduct : product.mem "vmul_2" offset = Cell.mk .real (store32 timesSquare) := by
    apply Weights.countTimesSquared_at rest 64 "vsum_2" "vto_copy_4" "vmul_2" scale offset valid
    · simpa only [index] using oldCount
    · simpa only [group] using original_decimal_scaling rest s total
  have atDivide : divided.mem "vdiv_3" 0 = Cell.mk .real (store32 perBatch) :=
    Weights.divideBatchConstant_at rest 1 "vdiv_3" afterLoss 0 (by decide)
  have atWeight : weighted.mem "vmul_5" 0 = Cell.mk .real (store32 factor) :=
    Weights.originalCoefficientConstant_at rest 1 "vdiv_3" "vmul_5" divided 0 (by decide) perBatch atDivide
  have still : weighted.mem "vmul_2" offset = Cell.mk .real (store32 timesSquare) :=
    (preserve (forward ++ [originalStage32 rest, originalStage33 rest]) product
      "vmul_2" offset (of_decide_eq_true rfl)).trans atProduct
  have applied := Weights.applyOriginalCoefficient_at rest 64 "vmul_5" "vmul_2" "vmul_6"
    weighted offset valid factor timesSquare atWeight (by simpa only [index] using still)
  have intCount := integer_count_fp32 (expertCount lane) (expert_count_small lane inside)
  have intFour : (integerWord 4).f32 = roundedCount .fp32 4 := integer_count_fp32 4 (by decide)
  simpa only [factor, perBatch, timesSquare, integer_one_fp32, intCount, intFour, squared_scale,
    originalCoefficient] using applied

theorem candidate_coefficients (rest : Algebra Word) (s : State Word)
    (total : s.mem "candidate_vsum_4" 3 = Cell.mk .int 12)
    (counts : ∀ lane < 16, s.mem "candidate_vsum_2" (48 + lane) =
      Cell.mk .int (Int.ofNat (expertCount lane))) :
    ∀ lane < 16, (execute (candidateLossSteps rest) s).mem "candidate_vmul_6" (48 + lane) =
      Cell.mk .real (store32 (candidateCoefficient (expertCount lane))) := by
  intro lane inside
  let offset := 48 + lane
  have valid : offset < 64 := by dsimp [offset]; omega
  have group : offset / 16 % 4 = 3 := by dsimp [offset]; omega
  have index : offset / 16 % 4 * 16 + offset % 16 = offset := by dsimp [offset]; omega
  let halves := (candidateStage20 rest).finish s
  let clamped := (candidateStage21 rest).finish halves
  let forward := [candidateStage22 rest, candidateStage23 rest]
  let weighted := execute forward clamped
  let squares := (candidateStage24 rest).finish weighted
  let doubled := (candidateStage25 rest).finish squares
  let loss := execute [candidateStage26 rest, candidateStage27 rest, candidateStage28 rest] doubled
  let constant := (candidateStage29 rest).finish loss
  let perBatchState := (candidateStage30 rest).finish constant
  let perTokenState := (candidateStage31 rest).finish perBatchState
  let initial := FP.mul .ieeeValue (integerWord 1).f32 (FP.round .fp32 .ieeeValue (52 / 25))
  let perBatch := FP.div .ieeeValue initial (integerWord 4).f32
  let perToken := FP.div .ieeeValue perBatch (integerWord 72).f32
  have atHalf : halves.mem "candidate_vfloor_divide" 3 = Cell.mk .int 6 :=
    Scale.halveInteger_at rest 4 _ _ s 3 (by decide) total
  have atClamp : clamped.mem "candidate_vclamp_min" 3 = Cell.mk .int 6 :=
    Scale.clampInteger_at rest 4 _ _ halves 3 (by decide) atHalf
  have stillClamp : weighted.mem "candidate_vclamp_min" 3 = Cell.mk .int 6 :=
    (preserve forward clamped "candidate_vclamp_min" 3 (of_decide_eq_true rfl)).trans atClamp
  have atSquare : squares.mem "candidate_vpow_1" 3 = Cell.mk .int 36 :=
    Scale.squareInteger_at rest 4 _ _ weighted 3 (by decide) stillClamp
  have atDouble : doubled.mem "candidate_vmul_3" 3 = Cell.mk .int 72 :=
    Scale.doubleInteger_at rest 4 _ _ squares 3 (by decide) atSquare
  have atConstant : constant.mem "candidate_vmul_5" 0 = Cell.mk .real (store32 initial) :=
    Weights.candidateCoefficientConstant_at rest 1 "candidate_vmul_5" loss 0 (by decide)
  have atBatch : perBatchState.mem "candidate_vdiv_2" 3 = Cell.mk .real (store32 perBatch) :=
    Weights.divideCandidateCoefficient_at rest 4 _ _ constant 3 (by decide) initial atConstant
  have stillDouble : perBatchState.mem "candidate_vmul_3" 3 = Cell.mk .int 72 :=
    (preserve [candidateStage26 rest, candidateStage27 rest, candidateStage28 rest,
      candidateStage29 rest, candidateStage30 rest] doubled "candidate_vmul_3" 3 (of_decide_eq_true rfl)).trans atDouble
  have atToken : perTokenState.mem "candidate_vdiv_3" 3 = Cell.mk .real (store32 perToken) :=
    Weights.scaleCandidateCoefficient_at rest 4 _ _ _ perBatchState 3 (by decide) perBatch 72 atBatch stillDouble
  have stillCount : perTokenState.mem "candidate_vsum_2" offset =
      Cell.mk .int (Int.ofNat (expertCount lane)) :=
    (preserve [candidateStage20 rest, candidateStage21 rest, candidateStage22 rest,
      candidateStage23 rest, candidateStage24 rest, candidateStage25 rest, candidateStage26 rest,
      candidateStage27 rest, candidateStage28 rest, candidateStage29 rest, candidateStage30 rest,
      candidateStage31 rest] s "candidate_vsum_2" offset (of_decide_eq_true rfl)).trans (counts lane inside)
  have applied := Weights.applyCandidateCoefficient_at rest 64 "candidate_vdiv_3" "candidate_vsum_2"
    "candidate_vmul_6" perTokenState offset valid perToken (expertCount lane)
    (by simpa only [group] using atToken) (by simpa only [index] using stillCount)
  have intCount := integer_count_fp32 (expertCount lane) (expert_count_small lane inside)
  have intFour : (integerWord 4).f32 = roundedCount .fp32 4 := integer_count_fp32 4 (by decide)
  have intTotal : (integerWord 72).f32 = roundedCount .fp32 (2 * 6 ^ 2) :=
    integer_count_fp32 72 (by decide)
  simpa only [initial, perBatch, perToken, integer_one_fp32, intCount, intFour, intTotal,
    candidateCoefficient] using applied

#axiomsClean original_decimal_scaling
#axiomsClean original_coefficients
#axiomsClean candidate_coefficients

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
