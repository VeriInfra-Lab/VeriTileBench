import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.RoutingGroup

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open CounterexampleInputs (bounds model)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def originalFirstGroup : Group where
  regions := SortExecution.originalFirstRegions
  scatter := Scatter.originalFirst
  gate := "vge"
  present := "vto_copy_2"
  enabled := "vbitwise_not"
  mask := "vbitwise_and"
  valueStem := "r11"
  indexStem := "r12"
  zeroStem := "r13"
  presentStem := "r15"
  enabledStem := "r16"
  maskStem := "r17"

theorem originalFirst_exact :
    ((StageSources.originalStages.drop 11).take 7).flatten = groupCode originalFirstGroup := rfl

theorem originalFirst_linked : GroupLinks originalFirstGroup := by
  constructor <;> decide +kernel

theorem originalFirst_fits : GroupBounds originalFirstGroup bounds := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

def candidateFirstGroup : Group where
  regions := SortExecution.candidateFirstRegions
  scatter := Scatter.candidateFirst
  gate := "candidate_vge"
  present := "candidate_vto_copy_2"
  enabled := "candidate_vbitwise_not"
  mask := "candidate_vmul"
  valueStem := "r11"
  indexStem := "r12"
  zeroStem := "r13"
  presentStem := "r15"
  enabledStem := "r16"
  maskStem := "r17"

theorem candidateFirst_exact :
    ((StageSources.candidateStages.drop 11).take 7).flatten = groupCode candidateFirstGroup := rfl

theorem candidateFirst_linked : GroupLinks candidateFirstGroup := by
  constructor <;> decide +kernel

theorem candidateFirst_fits : GroupBounds candidateFirstGroup bounds := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

def originalSecondGroup : Group where
  regions := SortExecution.originalSecondRegions
  scatter := Scatter.originalSecond
  gate := "vge_1"
  present := "vto_copy_5"
  enabled := "vbitwise_not_1"
  mask := "vbitwise_and_1"
  valueStem := "r26"
  indexStem := "r27"
  zeroStem := "r28"
  presentStem := "r30"
  enabledStem := "r31"
  maskStem := "r32"

theorem originalSecond_exact :
    ((StageSources.originalStages.drop 26).take 7).flatten = groupCode originalSecondGroup := rfl

theorem originalSecond_linked : GroupLinks originalSecondGroup := by
  constructor <;> decide +kernel

theorem originalSecond_fits : GroupBounds originalSecondGroup bounds := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

def candidateSecondGroup : Group where
  regions := SortExecution.candidateSecondRegions
  scatter := Scatter.candidateSecond
  gate := "candidate_vge_1"
  present := "candidate_vto_copy_5"
  enabled := "candidate_vbitwise_not_1"
  mask := "candidate_vmul_7"
  valueStem := "r26"
  indexStem := "r27"
  zeroStem := "r28"
  presentStem := "r30"
  enabledStem := "r31"
  maskStem := "r32"

theorem candidateSecond_exact :
    ((StageSources.candidateStages.drop 26).take 7).flatten = groupCode candidateSecondGroup := rfl

theorem candidateSecond_linked : GroupLinks candidateSecondGroup := by
  constructor <;> decide +kernel

theorem candidateSecond_fits : GroupBounds candidateSecondGroup bounds := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

#axiomsClean originalFirst_exact
#axiomsClean originalFirst_linked
#axiomsClean originalFirst_fits
#axiomsClean candidateFirst_exact
#axiomsClean candidateFirst_linked
#axiomsClean candidateFirst_fits
#axiomsClean originalSecond_exact
#axiomsClean originalSecond_linked
#axiomsClean originalSecond_fits
#axiomsClean candidateSecond_exact
#axiomsClean candidateSecond_linked
#axiomsClean candidateSecond_fits

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing
