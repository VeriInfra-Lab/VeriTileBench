import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.PrepareScores
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.NaNLiteral
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.PrepareScores

open VeriTile Triton FP.Structural
open CounterexampleInputs (bounds)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def firstStems : Registers := ⟨"r4", "r5", "r6", "r7", "r8", "r9", "r10"⟩
def secondStems : Registers := ⟨"r19", "r20", "r21", "r22", "r23", "r24", "r25"⟩

def originalFirst : Regions where
  widened := "vto_copy"
  sigmoid := "vsigmoid"
  summed := "vsum_1"
  denominator := "vadd"
  normalized := "vdiv"
  literalNaN := "literal_nan0"
  flags := "visnan"
  clean := "vwhere"

theorem originalFirst_source :
    ((StageSources.originalStages.drop 4).take 7).flatten = code firstStems originalFirst := rfl

theorem originalFirst_fits : Fits originalFirst bounds := by
  constructor <;> decide +kernel

theorem originalFirst_literal :
    StageSources.originalStages[0]! = NumericStages.nanSource "r0" 1 originalFirst.literalNaN := rfl

def candidateFirst : Regions where
  widened := "candidate_vto_copy"
  sigmoid := "candidate_vsigmoid"
  summed := "candidate_vsum_1"
  denominator := "candidate_vadd"
  normalized := "candidate_vdiv"
  literalNaN := "candidate_literal_nan0"
  flags := "candidate_visnan"
  clean := "candidate_vwhere"

theorem candidateFirst_source :
    ((StageSources.candidateStages.drop 4).take 7).flatten = code firstStems candidateFirst := rfl

theorem candidateFirst_fits : Fits candidateFirst bounds := by
  constructor <;> decide +kernel

theorem candidateFirst_literal :
    StageSources.candidateStages[0]! = NumericStages.nanSource "r0" 1 candidateFirst.literalNaN := rfl

def originalSecond : Regions where
  widened := "vto_copy_3"
  sigmoid := "vsigmoid_1"
  summed := "vsum_7"
  denominator := "vadd_1"
  normalized := "vdiv_3"
  literalNaN := "literal_nan1"
  flags := "visnan_1"
  clean := "vwhere_1"

theorem originalSecond_source :
    ((StageSources.originalStages.drop 19).take 7).flatten = code secondStems originalSecond := rfl

theorem originalSecond_fits : Fits originalSecond bounds := by
  constructor <;> decide +kernel

theorem originalSecond_literal :
    StageSources.originalStages[1]! = NumericStages.nanSource "r1" 1 originalSecond.literalNaN := rfl

def candidateSecond : Regions where
  widened := "candidate_vto_copy_3"
  sigmoid := "candidate_vsigmoid_1"
  summed := "candidate_vsum_7"
  denominator := "candidate_vadd_1"
  normalized := "candidate_vdiv_1"
  literalNaN := "candidate_literal_nan1"
  flags := "candidate_visnan_1"
  clean := "candidate_vwhere_1"

theorem candidateSecond_source :
    ((StageSources.candidateStages.drop 19).take 7).flatten = code secondStems candidateSecond := rfl

theorem candidateSecond_fits : Fits candidateSecond bounds := by
  constructor <;> decide +kernel

theorem candidateSecond_literal :
    StageSources.candidateStages[1]! = NumericStages.nanSource "r1" 1 candidateSecond.literalNaN := rfl

#axiomsClean originalFirst_source
#axiomsClean originalFirst_fits
#axiomsClean originalFirst_literal
#axiomsClean candidateFirst_source
#axiomsClean candidateFirst_fits
#axiomsClean candidateFirst_literal
#axiomsClean originalSecond_source
#axiomsClean originalSecond_fits
#axiomsClean originalSecond_literal
#axiomsClean candidateSecond_source
#axiomsClean candidateSecond_fits
#axiomsClean candidateSecond_literal

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.PrepareScores
