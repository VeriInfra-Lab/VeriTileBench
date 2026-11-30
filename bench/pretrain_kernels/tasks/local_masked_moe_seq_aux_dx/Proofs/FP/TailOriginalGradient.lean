import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientReductionOutput
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.OriginalGradientStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def originalStage35 (rest : Algebra Word) : Stage rest :=
  stage rest original35 (Gradient.originalCoefficientSource 512 "vmul_6" "vbitwise_not" "vmul_7") Gradient.originalCoefficient_source
    "vmul_7" 512 (Gradient.originalCoefficientRun rest 512 "vmul_6" "vbitwise_not" "vmul_7")
    (Gradient.originalCoefficient_safe rest 512 "vmul_6" "vbitwise_not" "vmul_7" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalCoefficient_frame rest 512 "vmul_6" "vbitwise_not" "vmul_7")

def originalStage36 (rest : Algebra Word) : Stage rest :=
  stage rest original36 (Gradient.originalFirstDivideSource 512 "vsigmoid" "vadd" "vdiv_4") Gradient.originalFirstDivide_source
    "vdiv_4" 512 (Gradient.originalFirstDivideRun rest 512 "vsigmoid" "vadd" "vdiv_4")
    (Gradient.originalFirstDivide_safe rest 512 "vsigmoid" "vadd" "vdiv_4" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalFirstDivide_frame rest 512 "vsigmoid" "vadd" "vdiv_4")

def originalStage37 (rest : Algebra Word) : Stage rest :=
  stage rest original37 (Gradient.originalSecondDivideSource 512 "vdiv_4" "vadd" "vdiv_5") Gradient.originalSecondDivide_source
    "vdiv_5" 512 (Gradient.originalSecondDivideRun rest 512 "vdiv_4" "vadd" "vdiv_5")
    (Gradient.originalSecondDivide_safe rest 512 "vdiv_4" "vadd" "vdiv_5" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalSecondDivide_frame rest 512 "vdiv_4" "vadd" "vdiv_5")

def originalStage38 (rest : Algebra Word) : Stage rest :=
  stage rest original38 (Gradient.originalNegativeSource 512 "vmul_7" "vneg") Gradient.originalNegative_source
    "vneg" 512 (Gradient.originalNegativeRun rest 512 "vmul_7" "vneg")
    (Gradient.originalNegative_safe rest 512 "vmul_7" "vneg" bounds (by decide +kernel) (by decide +kernel))
    (Gradient.originalNegative_frame rest 512 "vmul_7" "vneg")

def originalStage39 (rest : Algebra Word) : Stage rest :=
  stage rest original39 (Gradient.originalNegativeProductSource 512 "vneg" "vdiv_5" "vmul_8") Gradient.originalNegativeProduct_source
    "vmul_8" 512 (Gradient.originalNegativeProductRun rest 512 "vneg" "vdiv_5" "vmul_8")
    (Gradient.originalNegativeProduct_safe rest 512 "vneg" "vdiv_5" "vmul_8" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalNegativeProduct_frame rest 512 "vneg" "vdiv_5" "vmul_8")

def originalStage40 (rest : Algebra Word) : Stage rest :=
  stage rest original40 (Gradient.originalDirectDivideSource 512 "vmul_7" "vadd" "vdiv_6") Gradient.originalDirectDivide_source
    "vdiv_6" 512 (Gradient.originalDirectDivideRun rest 512 "vmul_7" "vadd" "vdiv_6")
    (Gradient.originalDirectDivide_safe rest 512 "vmul_7" "vadd" "vdiv_6" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalDirectDivide_frame rest 512 "vmul_7" "vadd" "vdiv_6")

def originalStage41 (rest : Algebra Word) : Stage rest :=
  stage rest original41 (originalGradientSumSource 32 "vmul_8" "vsum_6") originalGradientSum_source
    "vsum_6" 32 (originalGradientSumRun rest 32 "vmul_8" "vsum_6")
    (originalGradientSum_safe rest 32 "vmul_8" "vsum_6" bounds (by decide +kernel) (by decide +kernel))
    (originalGradientSum_frame rest 32 "vmul_8" "vsum_6")

def originalStage42 (rest : Algebra Word) : Stage rest :=
  stage rest original42 (Gradient.originalCombineSource 512 "vdiv_6" "vsum_6" "vadd_1") Gradient.originalCombine_source
    "vadd_1" 512 (Gradient.originalCombineRun rest 512 "vdiv_6" "vsum_6" "vadd_1")
    (Gradient.originalCombine_safe rest 512 "vdiv_6" "vsum_6" "vadd_1" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalCombine_frame rest 512 "vdiv_6" "vsum_6" "vadd_1")

def originalStage43 (rest : Algebra Word) : Stage rest :=
  stage rest original43 (Gradient.originalSigmoidBackwardSource 512 "vadd_1" "vsigmoid" "vsigmoid_backward") Gradient.originalSigmoidBackward_source
    "vsigmoid_backward" 512 (Gradient.originalSigmoidBackwardRun rest 512 "vadd_1" "vsigmoid" "vsigmoid_backward")
    (Gradient.originalSigmoidBackward_safe rest 512 "vadd_1" "vsigmoid" "vsigmoid_backward" bounds (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (Gradient.originalSigmoidBackward_frame rest 512 "vadd_1" "vsigmoid" "vsigmoid_backward")

def originalStage44 (rest : Algebra Word) : Stage rest :=
  stage rest original44 (Gradient.originalNarrowSource 512 "vsigmoid_backward" "vto_copy_5") Gradient.originalNarrow_source
    "vto_copy_5" 512 (Gradient.originalNarrowRun rest 512 "vsigmoid_backward" "vto_copy_5")
    (Gradient.originalNarrow_safe rest 512 "vsigmoid_backward" "vto_copy_5" bounds (by decide +kernel) (by decide +kernel))
    (Gradient.originalNarrow_frame rest 512 "vsigmoid_backward" "vto_copy_5")

def originalStage45 (rest : Algebra Word) : Stage rest :=
  stage rest original45 (originalPublishSource 512 "vto_copy_5" "out") originalPublish_source
    "out" 512 (originalPublishRun rest 512 "vto_copy_5" "out")
    (originalPublish_safe rest 512 "vto_copy_5" "out" bounds (by decide +kernel) (by decide +kernel))
    (originalPublish_frame rest 512 "vto_copy_5" "out")

def originalGradientSteps (rest : Algebra Word) : List (Stage rest) :=
  [originalStage35 rest,
   originalStage36 rest,
   originalStage37 rest,
   originalStage38 rest,
   originalStage39 rest,
   originalStage40 rest,
   originalStage41 rest,
   originalStage42 rest,
   originalStage43 rest,
   originalStage44 rest,
   originalStage45 rest]

#axiomsClean originalGradientSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
