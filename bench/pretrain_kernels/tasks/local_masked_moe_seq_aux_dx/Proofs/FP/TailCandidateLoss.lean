import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateWeightStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScaleStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def candidateStage20 (rest : Algebra Word) : Stage rest :=
  stage rest candidate20 (Scale.halveIntegerSource 4 "candidate_vsum_4" "candidate_vfloor_divide") Scale.halveInteger_source
    "candidate_vfloor_divide" 4 (Scale.halveIntegerRun rest 4 "candidate_vsum_4" "candidate_vfloor_divide")
    (Scale.halveInteger_safe rest 4 "candidate_vsum_4" "candidate_vfloor_divide" bounds (by decide +kernel) (by decide +kernel))
    (Scale.halveInteger_frame rest 4 "candidate_vsum_4" "candidate_vfloor_divide")

def candidateStage21 (rest : Algebra Word) : Stage rest :=
  stage rest candidate21 (Scale.clampIntegerSource 4 "candidate_vfloor_divide" "candidate_vclamp_min") Scale.clampInteger_source
    "candidate_vclamp_min" 4 (Scale.clampIntegerRun rest 4 "candidate_vfloor_divide" "candidate_vclamp_min")
    (Scale.clampInteger_safe rest 4 "candidate_vfloor_divide" "candidate_vclamp_min" bounds (by decide +kernel) (by decide +kernel))
    (Scale.clampInteger_frame rest 4 "candidate_vfloor_divide" "candidate_vclamp_min")

def candidateStage22 (rest : Algebra Word) : Stage rest :=
  stage rest candidate22 (Weights.multiplyProbabilitiesByCountsSource 64 "candidate_vsum_3" "candidate_vsum_2" "candidate_vmul_2") Weights.multiplyProbabilitiesByCounts_source
    "candidate_vmul_2" 64 (Weights.multiplyProbabilitiesByCountsRun rest 64 "candidate_vsum_3" "candidate_vsum_2" "candidate_vmul_2")
    (Weights.multiplyProbabilitiesByCounts_safe rest 64 "candidate_vsum_3" "candidate_vsum_2" "candidate_vmul_2" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.multiplyProbabilitiesByCounts_frame rest 64 "candidate_vsum_3" "candidate_vsum_2" "candidate_vmul_2")

def candidateStage23 (rest : Algebra Word) : Stage rest :=
  stage rest candidate23 (Weights.sumWeightedRowsSource 4 "candidate_vmul_2" "candidate_vsum_5") Weights.sumWeightedRows_source
    "candidate_vsum_5" 4 (Weights.sumWeightedRowsRun rest 4 "candidate_vmul_2" "candidate_vsum_5")
    (Weights.sumWeightedRows_safe rest 4 "candidate_vmul_2" "candidate_vsum_5" bounds (by decide +kernel) (by decide +kernel))
    (Weights.sumWeightedRows_frame rest 4 "candidate_vmul_2" "candidate_vsum_5")

def candidateStage24 (rest : Algebra Word) : Stage rest :=
  stage rest candidate24 (Scale.squareIntegerSource 4 "candidate_vclamp_min" "candidate_vpow_1") Scale.squareInteger_source
    "candidate_vpow_1" 4 (Scale.squareIntegerRun rest 4 "candidate_vclamp_min" "candidate_vpow_1")
    (Scale.squareInteger_safe rest 4 "candidate_vclamp_min" "candidate_vpow_1" bounds (by decide +kernel) (by decide +kernel))
    (Scale.squareInteger_frame rest 4 "candidate_vclamp_min" "candidate_vpow_1")

def candidateStage25 (rest : Algebra Word) : Stage rest :=
  stage rest candidate25 (Scale.doubleIntegerSource 4 "candidate_vpow_1" "candidate_vmul_3") Scale.doubleInteger_source
    "candidate_vmul_3" 4 (Scale.doubleIntegerRun rest 4 "candidate_vpow_1" "candidate_vmul_3")
    (Scale.doubleInteger_safe rest 4 "candidate_vpow_1" "candidate_vmul_3" bounds (by decide +kernel) (by decide +kernel))
    (Scale.doubleInteger_frame rest 4 "candidate_vpow_1" "candidate_vmul_3")

def candidateStage26 (rest : Algebra Word) : Stage rest :=
  stage rest candidate26 (Scale.normalizeSequenceSource 4 "candidate_vsum_5" "candidate_vmul_3" "candidate_vdiv_1") Scale.normalizeSequence_source
    "candidate_vdiv_1" 4 (Scale.normalizeSequenceRun rest 4 "candidate_vsum_5" "candidate_vmul_3" "candidate_vdiv_1")
    (Scale.normalizeSequence_safe rest 4 "candidate_vsum_5" "candidate_vmul_3" "candidate_vdiv_1" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Scale.normalizeSequence_frame rest 4 "candidate_vsum_5" "candidate_vmul_3" "candidate_vdiv_1")

def candidateStage27 (rest : Algebra Word) : Stage rest :=
  stage rest candidate27 (Weights.meanForwardLossSource "candidate_vdiv_1" "candidate_vmean") Weights.meanForwardLoss_source
    "candidate_vmean" 1 (Weights.meanForwardLossRun rest "candidate_vdiv_1" "candidate_vmean")
    (Weights.meanForwardLoss_safe rest "candidate_vdiv_1" "candidate_vmean" bounds (by decide +kernel) (by decide +kernel))
    (Weights.meanForwardLoss_frame rest "candidate_vdiv_1" "candidate_vmean")

def candidateStage28 (rest : Algebra Word) : Stage rest :=
  stage rest candidate28 (Weights.weightForwardLossSource 1 "candidate_vmean" "candidate_vmul_4") Weights.weightForwardLoss_source
    "candidate_vmul_4" 1 (Weights.weightForwardLossRun rest 1 "candidate_vmean" "candidate_vmul_4")
    (Weights.weightForwardLoss_safe rest 1 "candidate_vmean" "candidate_vmul_4" bounds (by decide +kernel) (by decide +kernel))
    (Weights.weightForwardLoss_frame rest 1 "candidate_vmean" "candidate_vmul_4")

def candidateStage29 (rest : Algebra Word) : Stage rest :=
  stage rest candidate29 (Weights.candidateCoefficientConstantSource 1 "candidate_vmul_5") Weights.candidateCoefficientConstant_source
    "candidate_vmul_5" 1 (Weights.candidateCoefficientConstantRun rest 1 "candidate_vmul_5")
    (Weights.candidateCoefficientConstant_safe rest 1 "candidate_vmul_5" bounds (by decide +kernel))
    (Weights.candidateCoefficientConstant_frame rest 1 "candidate_vmul_5")

def candidateStage30 (rest : Algebra Word) : Stage rest :=
  stage rest candidate30 (Weights.divideCandidateCoefficientSource 4 "candidate_vmul_5" "candidate_vdiv_2") Weights.divideCandidateCoefficient_source
    "candidate_vdiv_2" 4 (Weights.divideCandidateCoefficientRun rest 4 "candidate_vmul_5" "candidate_vdiv_2")
    (Weights.divideCandidateCoefficient_safe rest 4 "candidate_vmul_5" "candidate_vdiv_2" bounds (by decide +kernel) (by decide +kernel))
    (Weights.divideCandidateCoefficient_frame rest 4 "candidate_vmul_5" "candidate_vdiv_2")

def candidateStage31 (rest : Algebra Word) : Stage rest :=
  stage rest candidate31 (Weights.scaleCandidateCoefficientSource 4 "candidate_vdiv_2" "candidate_vmul_3" "candidate_vdiv_3") Weights.scaleCandidateCoefficient_source
    "candidate_vdiv_3" 4 (Weights.scaleCandidateCoefficientRun rest 4 "candidate_vdiv_2" "candidate_vmul_3" "candidate_vdiv_3")
    (Weights.scaleCandidateCoefficient_safe rest 4 "candidate_vdiv_2" "candidate_vmul_3" "candidate_vdiv_3" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.scaleCandidateCoefficient_frame rest 4 "candidate_vdiv_2" "candidate_vmul_3" "candidate_vdiv_3")

def candidateStage32 (rest : Algebra Word) : Stage rest :=
  stage rest candidate32 (Weights.applyCandidateCoefficientSource 64 "candidate_vdiv_3" "candidate_vsum_2" "candidate_vmul_6") Weights.applyCandidateCoefficient_source
    "candidate_vmul_6" 64 (Weights.applyCandidateCoefficientRun rest 64 "candidate_vdiv_3" "candidate_vsum_2" "candidate_vmul_6")
    (Weights.applyCandidateCoefficient_safe rest 64 "candidate_vdiv_3" "candidate_vsum_2" "candidate_vmul_6" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.applyCandidateCoefficient_frame rest 64 "candidate_vdiv_3" "candidate_vsum_2" "candidate_vmul_6")

def candidateLossSteps (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage20 rest,
   candidateStage21 rest,
   candidateStage22 rest,
   candidateStage23 rest,
   candidateStage24 rest,
   candidateStage25 rest,
   candidateStage26 rest,
   candidateStage27 rest,
   candidateStage28 rest,
   candidateStage29 rest,
   candidateStage30 rest,
   candidateStage31 rest,
   candidateStage32 rest]

#axiomsClean candidateLossSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
