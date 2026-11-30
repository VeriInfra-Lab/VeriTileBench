import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.CandidateGradientStages
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientReductionOutput

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def candidateStage33 (rest : Algebra Word) : Stage rest :=
  stage rest candidate33 (Gradient.candidateCoefficientSource 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7") Gradient.candidateCoefficient_source
    "candidate_vmul_7" 512 (Gradient.candidateCoefficientRun rest 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7")
    (Gradient.candidateCoefficient_safe rest 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateCoefficient_frame rest 512 "candidate_vmul_6" "candidate_vbitwise_not" "candidate_vmul_7")

def candidateStage34 (rest : Algebra Word) : Stage rest :=
  stage rest candidate34 (Gradient.candidateFirstDivideSource 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4") Gradient.candidateFirstDivide_source
    "candidate_vdiv_4" 512 (Gradient.candidateFirstDivideRun rest 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4")
    (Gradient.candidateFirstDivide_safe rest 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateFirstDivide_frame rest 512 "candidate_vsigmoid" "candidate_vadd" "candidate_vdiv_4")

def candidateStage35 (rest : Algebra Word) : Stage rest :=
  stage rest candidate35 (Gradient.candidateSecondDivideSource 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5") Gradient.candidateSecondDivide_source
    "candidate_vdiv_5" 512 (Gradient.candidateSecondDivideRun rest 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5")
    (Gradient.candidateSecondDivide_safe rest 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateSecondDivide_frame rest 512 "candidate_vdiv_4" "candidate_vadd" "candidate_vdiv_5")

def candidateStage36 (rest : Algebra Word) : Stage rest :=
  stage rest candidate36 (Gradient.candidateNegativeSource 512 "candidate_vmul_7" "candidate_vneg") Gradient.candidateNegative_source
    "candidate_vneg" 512 (Gradient.candidateNegativeRun rest 512 "candidate_vmul_7" "candidate_vneg")
    (Gradient.candidateNegative_safe rest 512 "candidate_vmul_7" "candidate_vneg" bounds (by decide +kernel) (by decide +kernel))
    (Gradient.candidateNegative_frame rest 512 "candidate_vmul_7" "candidate_vneg")

def candidateStage37 (rest : Algebra Word) : Stage rest :=
  stage rest candidate37 (Gradient.candidateNegativeProductSource 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8") Gradient.candidateNegativeProduct_source
    "candidate_vmul_8" 512 (Gradient.candidateNegativeProductRun rest 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8")
    (Gradient.candidateNegativeProduct_safe rest 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateNegativeProduct_frame rest 512 "candidate_vneg" "candidate_vdiv_5" "candidate_vmul_8")

def candidateStage38 (rest : Algebra Word) : Stage rest :=
  stage rest candidate38 (Gradient.candidateDirectDivideSource 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6") Gradient.candidateDirectDivide_source
    "candidate_vdiv_6" 512 (Gradient.candidateDirectDivideRun rest 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6")
    (Gradient.candidateDirectDivide_safe rest 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateDirectDivide_frame rest 512 "candidate_vmul_7" "candidate_vadd" "candidate_vdiv_6")

def candidateStage39 (rest : Algebra Word) : Stage rest :=
  stage rest candidate39 (candidateGradientSumSource 32 "candidate_vmul_8" "candidate_vsum_6") candidateGradientSum_source
    "candidate_vsum_6" 32 (candidateGradientSumRun rest 32 "candidate_vmul_8" "candidate_vsum_6")
    (candidateGradientSum_safe rest 32 "candidate_vmul_8" "candidate_vsum_6" bounds (by decide +kernel) (by decide +kernel))
    (candidateGradientSum_frame rest 32 "candidate_vmul_8" "candidate_vsum_6")

def candidateStage40 (rest : Algebra Word) : Stage rest :=
  stage rest candidate40 (Gradient.candidateCombineSource 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1") Gradient.candidateCombine_source
    "candidate_vadd_1" 512 (Gradient.candidateCombineRun rest 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1")
    (Gradient.candidateCombine_safe rest 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateCombine_frame rest 512 "candidate_vdiv_6" "candidate_vsum_6" "candidate_vadd_1")

def candidateStage41 (rest : Algebra Word) : Stage rest :=
  stage rest candidate41 (Gradient.candidateSigmoidBackwardSource 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward") Gradient.candidateSigmoidBackward_source
    "candidate_vsigmoid_backward" 512 (Gradient.candidateSigmoidBackwardRun rest 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward")
    (Gradient.candidateSigmoidBackward_safe rest 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.candidateSigmoidBackward_frame rest 512 "candidate_vadd_1" "candidate_vsigmoid" "candidate_vsigmoid_backward")

def candidateStage42 (rest : Algebra Word) : Stage rest :=
  stage rest candidate42 (Gradient.candidateNarrowSource 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3") Gradient.candidateNarrow_source
    "candidate_vto_copy_3" 512 (Gradient.candidateNarrowRun rest 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3")
    (Gradient.candidateNarrow_safe rest 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3" bounds (by decide +kernel) (by decide +kernel))
    (Gradient.candidateNarrow_frame rest 512 "candidate_vsigmoid_backward" "candidate_vto_copy_3")

def candidateStage43 (rest : Algebra Word) : Stage rest :=
  stage rest candidate43 (candidatePublishSource 512 "candidate_vto_copy_3" "out") candidatePublish_source
    "out" 512 (candidatePublishRun rest 512 "candidate_vto_copy_3" "out")
    (candidatePublish_safe rest 512 "candidate_vto_copy_3" "out" bounds (by decide +kernel) (by decide +kernel))
    (candidatePublish_frame rest 512 "candidate_vto_copy_3" "out")

def candidateGradientSteps (rest : Algebra Word) : List (Stage rest) :=
  [candidateStage33 rest,
   candidateStage34 rest,
   candidateStage35 rest,
   candidateStage36 rest,
   candidateStage37 rest,
   candidateStage38 rest,
   candidateStage39 rest,
   candidateStage40 rest,
   candidateStage41 rest,
   candidateStage42 rest,
   candidateStage43 rest]

#axiomsClean candidateGradientSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
