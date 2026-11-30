import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ExpertScoreSum
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalWeightStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def originalStage26 (rest : Algebra Word) : Stage rest :=
  stage rest original26 (Weights.countTimesSquaredSource 64 "vsum_2" "vto_copy_4" "vmul_2") Weights.countTimesSquared_source
    "vmul_2" 64 (Weights.countTimesSquaredRun rest 64 "vsum_2" "vto_copy_4" "vmul_2")
    (Weights.countTimesSquared_safe rest 64 "vsum_2" "vto_copy_4" "vmul_2" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.countTimesSquared_frame rest 64 "vsum_2" "vto_copy_4" "vmul_2")

def originalStage27 (rest : Algebra Word) : Stage rest :=
  stage rest original27 (originalExpertSource 64 "vmul" "vsum_4") originalExpert_source
    "vsum_4" 64 (originalExpertRun rest 64 "vmul" "vsum_4")
    (originalExpert_safe rest 64 "vmul" "vsum_4" bounds (by decide +kernel) (by decide +kernel))
    (originalExpert_frame rest 64 "vmul" "vsum_4")

def originalStage28 (rest : Algebra Word) : Stage rest :=
  stage rest original28 (Weights.combineExpertProbabilitiesSource 64 "vsum_4" "vmul_2" "vmul_3") Weights.combineExpertProbabilities_source
    "vmul_3" 64 (Weights.combineExpertProbabilitiesRun rest 64 "vsum_4" "vmul_2" "vmul_3")
    (Weights.combineExpertProbabilities_safe rest 64 "vsum_4" "vmul_2" "vmul_3" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.combineExpertProbabilities_frame rest 64 "vsum_4" "vmul_2" "vmul_3")

def originalStage29 (rest : Algebra Word) : Stage rest :=
  stage rest original29 (Weights.sumWeightedExpertsSource "vmul_3" "vsum_5") Weights.sumWeightedExperts_source
    "vsum_5" 1 (Weights.sumWeightedExpertsRun rest "vmul_3" "vsum_5")
    (Weights.sumWeightedExperts_safe rest "vmul_3" "vsum_5" bounds (by decide +kernel) (by decide +kernel))
    (Weights.sumWeightedExperts_frame rest "vmul_3" "vsum_5")

def originalStage30 (rest : Algebra Word) : Stage rest :=
  stage rest original30 (Weights.multiplyLossWeightSource 1 "vsum_5" "vmul_4") Weights.multiplyLossWeight_source
    "vmul_4" 1 (Weights.multiplyLossWeightRun rest 1 "vsum_5" "vmul_4")
    (Weights.multiplyLossWeight_safe rest 1 "vsum_5" "vmul_4" bounds (by decide +kernel) (by decide +kernel))
    (Weights.multiplyLossWeight_frame rest 1 "vsum_5" "vmul_4")

def originalStage31 (rest : Algebra Word) : Stage rest :=
  stage rest original31 (Weights.divideForwardLossSource 1 "vmul_4" "vdiv_2") Weights.divideForwardLoss_source
    "vdiv_2" 1 (Weights.divideForwardLossRun rest 1 "vmul_4" "vdiv_2")
    (Weights.divideForwardLoss_safe rest 1 "vmul_4" "vdiv_2" bounds (by decide +kernel) (by decide +kernel))
    (Weights.divideForwardLoss_frame rest 1 "vmul_4" "vdiv_2")

def originalStage32 (rest : Algebra Word) : Stage rest :=
  stage rest original32 (Weights.divideBatchConstantSource 1 "vdiv_3") Weights.divideBatchConstant_source
    "vdiv_3" 1 (Weights.divideBatchConstantRun rest 1 "vdiv_3")
    (Weights.divideBatchConstant_safe rest 1 "vdiv_3" bounds (by decide +kernel))
    (Weights.divideBatchConstant_frame rest 1 "vdiv_3")

def originalStage33 (rest : Algebra Word) : Stage rest :=
  stage rest original33 (Weights.originalCoefficientConstantSource 1 "vdiv_3" "vmul_5") Weights.originalCoefficientConstant_source
    "vmul_5" 1 (Weights.originalCoefficientConstantRun rest 1 "vdiv_3" "vmul_5")
    (Weights.originalCoefficientConstant_safe rest 1 "vdiv_3" "vmul_5" bounds (by decide +kernel) (by decide +kernel))
    (Weights.originalCoefficientConstant_frame rest 1 "vdiv_3" "vmul_5")

def originalStage34 (rest : Algebra Word) : Stage rest :=
  stage rest original34 (Weights.applyOriginalCoefficientSource 64 "vmul_5" "vmul_2" "vmul_6") Weights.applyOriginalCoefficient_source
    "vmul_6" 64 (Weights.applyOriginalCoefficientRun rest 64 "vmul_5" "vmul_2" "vmul_6")
    (Weights.applyOriginalCoefficient_safe rest 64 "vmul_5" "vmul_2" "vmul_6" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Weights.applyOriginalCoefficient_frame rest 64 "vmul_5" "vmul_2" "vmul_6")

def originalLossSteps (rest : Algebra Word) : List (Stage rest) :=
  [originalStage26 rest,
   originalStage27 rest,
   originalStage28 rest,
   originalStage29 rest,
   originalStage30 rest,
   originalStage31 rest,
   originalStage32 rest,
   originalStage33 rest,
   originalStage34 rest]

#axiomsClean originalLossSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
