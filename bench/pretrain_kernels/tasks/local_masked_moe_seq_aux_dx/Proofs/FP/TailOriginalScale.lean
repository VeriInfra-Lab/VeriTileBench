import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailExecution
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScaleStages

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def originalStage19 (rest : Algebra Word) : Stage rest :=
  stage rest original19 (Scale.toBinary64Source 4 "vsum_3" "vto_copy_3") Scale.toBinary64_source
    "vto_copy_3" 4 (Scale.toBinary64Run rest 4 "vsum_3" "vto_copy_3")
    (Scale.toBinary64_safe rest 4 "vsum_3" "vto_copy_3" bounds (by decide +kernel) (by decide +kernel))
    (Scale.toBinary64_frame rest 4 "vsum_3" "vto_copy_3")

def originalStage20 (rest : Algebra Word) : Stage rest :=
  stage rest original20 (Scale.halveCountSource 4 "vto_copy_3" "vdiv_1") Scale.halveCount_source
    "vdiv_1" 4 (Scale.halveCountRun rest 4 "vto_copy_3" "vdiv_1")
    (Scale.halveCount_safe rest 4 "vto_copy_3" "vdiv_1" bounds (by decide +kernel) (by decide +kernel))
    (Scale.halveCount_frame rest 4 "vto_copy_3" "vdiv_1")

def originalStage21 (rest : Algebra Word) : Stage rest :=
  stage rest original21 (Scale.clampCountSource 4 "vdiv_1" "vclamp_min") Scale.clampCount_source
    "vclamp_min" 4 (Scale.clampCountRun rest 4 "vdiv_1" "vclamp_min")
    (Scale.clampCount_safe rest 4 "vdiv_1" "vclamp_min" bounds (by decide +kernel) (by decide +kernel))
    (Scale.clampCount_frame rest 4 "vdiv_1" "vclamp_min")

def originalStage22 (rest : Algebra Word) : Stage rest :=
  stage rest original22 (Scale.reciprocalSource 4 "vclamp_min" "vreciprocal") Scale.reciprocal_source
    "vreciprocal" 4 (Scale.reciprocalRun rest 4 "vclamp_min" "vreciprocal")
    (Scale.reciprocal_safe rest 4 "vclamp_min" "vreciprocal" bounds (by decide +kernel) (by decide +kernel))
    (Scale.reciprocal_frame rest 4 "vclamp_min" "vreciprocal")

def originalStage23 (rest : Algebra Word) : Stage rest :=
  stage rest original23 (Scale.scaleReciprocalSource 4 "vreciprocal" "vmul_1") Scale.scaleReciprocal_source
    "vmul_1" 4 (Scale.scaleReciprocalRun rest 4 "vreciprocal" "vmul_1")
    (Scale.scaleReciprocal_safe rest 4 "vreciprocal" "vmul_1" bounds (by decide +kernel) (by decide +kernel))
    (Scale.scaleReciprocal_frame rest 4 "vreciprocal" "vmul_1")

def originalStage24 (rest : Algebra Word) : Stage rest :=
  stage rest original24 (Scale.squareReciprocalSource 4 "vmul_1" "vpow_1") Scale.squareReciprocal_source
    "vpow_1" 4 (Scale.squareReciprocalRun rest 4 "vmul_1" "vpow_1")
    (Scale.squareReciprocal_safe rest 4 "vmul_1" "vpow_1" bounds (by decide +kernel) (by decide +kernel))
    (Scale.squareReciprocal_frame rest 4 "vmul_1" "vpow_1")

def originalStage25 (rest : Algebra Word) : Stage rest :=
  stage rest original25 (Scale.narrowScaleSource 4 "vpow_1" "vto_copy_4") Scale.narrowScale_source
    "vto_copy_4" 4 (Scale.narrowScaleRun rest 4 "vpow_1" "vto_copy_4")
    (Scale.narrowScale_safe rest 4 "vpow_1" "vto_copy_4" bounds (by decide +kernel) (by decide +kernel))
    (Scale.narrowScale_frame rest 4 "vpow_1" "vto_copy_4")

def originalScaleSteps (rest : Algebra Word) : List (Stage rest) :=
  [originalStage19 rest,
   originalStage20 rest,
   originalStage21 rest,
   originalStage22 rest,
   originalStage23 rest,
   originalStage24 rest,
   originalStage25 rest]

#axiomsClean originalScaleSteps

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
