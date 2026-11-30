import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.DenseBool

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing

open VeriTile Triton
open DenseBool (indices code)

noncomputable section
set_option maxRecDepth 16000

def blockNumber (n stride groups : Nat) (stem : String) : Op .nat [n] :=
  .mod .nat .scalarR (.div .nat .scalarR (indices n stem) (.constNat stride)) (.constNat groups)

def blockOffset (n stride : Nat) (stem : String) : Op .nat [n] :=
  .mod .nat .scalarR (indices n stem) (.constNat stride)

def blockedAddress (n stride groups : Nat) (stem : String) : Op .nat [n] :=
  .add .nat (.consSame .nil) (.mul .nat .scalarR (blockNumber n stride groups stem) (.constNat stride))
    (blockOffset n stride stem)

def gateExpr (stem : String) (lengths : RegionName) : Op .bool [32] :=
  .ge .int (.consSame .nil) (.castNatToInt (blockOffset 32 8 stem))
    (.load .int (.region (Region.cast lengths) (blockNumber 32 8 4 stem)) .none)

def presentExpr (stem : String) (scatter : RegionName) : Op .bool [512] :=
  .ne .int .scalarR (.load .int (.region (Region.cast scatter) (blockedAddress 512 16 32 stem)) .none)
    (.full [] (.constInt 0))

def activeExpr (stem : String) (inactive : RegionName) : Op .bool [32] :=
  .boolNot (.load .bool (.region (Region.cast inactive) (blockedAddress 32 8 4 stem)) .none)

def maskExpr (stem : String) (present active : RegionName) : Op .bool [512] :=
  .boolAnd (.consSame .nil)
    (.load .bool (.region (Region.cast present) (blockedAddress 512 16 32 stem)) .none)
    (.load .bool (.region (Region.cast active) (blockNumber 512 16 32 stem)) .none)

theorem originalFirst_gate_source : StageSources.originalStages[2]! =
    code 32 "r2" (gateExpr "r2" "constantf1ebabb642") "vge" := rfl

theorem originalFirst_present_source : StageSources.originalStages[15]! =
    code 512 "r15" (presentExpr "r15" "vscatter") "vto_copy_2" := rfl

theorem originalFirst_active_source : StageSources.originalStages[16]! =
    code 32 "r16" (activeExpr "r16" "vge") "vbitwise_not" := rfl

theorem originalFirst_mask_source : StageSources.originalStages[17]! =
    code 512 "r17" (maskExpr "r17" "vto_copy_2" "vbitwise_not") "vbitwise_and" := rfl

theorem originalSecond_gate_source : StageSources.originalStages[3]! =
    code 32 "r3" (gateExpr "r3" "constant0d12534efc") "vge_1" := rfl

theorem originalSecond_present_source : StageSources.originalStages[30]! =
    code 512 "r30" (presentExpr "r30" "vscatter_1") "vto_copy_5" := rfl

theorem originalSecond_active_source : StageSources.originalStages[31]! =
    code 32 "r31" (activeExpr "r31" "vge_1") "vbitwise_not_1" := rfl

theorem originalSecond_mask_source : StageSources.originalStages[32]! =
    code 512 "r32" (maskExpr "r32" "vto_copy_5" "vbitwise_not_1") "vbitwise_and_1" := rfl

theorem candidateFirst_gate_source : StageSources.candidateStages[2]! =
    code 32 "r2" (gateExpr "r2" "constantf1ebabb642") "candidate_vge" := rfl

theorem candidateFirst_present_source : StageSources.candidateStages[15]! =
    code 512 "r15" (presentExpr "r15" "candidate_vscatter") "candidate_vto_copy_2" := rfl

theorem candidateFirst_active_source : StageSources.candidateStages[16]! =
    code 32 "r16" (activeExpr "r16" "candidate_vge") "candidate_vbitwise_not" := rfl

theorem candidateFirst_mask_source : StageSources.candidateStages[17]! =
    code 512 "r17" (maskExpr "r17" "candidate_vto_copy_2" "candidate_vbitwise_not") "candidate_vmul" := rfl

theorem candidateSecond_gate_source : StageSources.candidateStages[3]! =
    code 32 "r3" (gateExpr "r3" "constant0d12534efc") "candidate_vge_1" := rfl

theorem candidateSecond_present_source : StageSources.candidateStages[30]! =
    code 512 "r30" (presentExpr "r30" "candidate_vscatter_1") "candidate_vto_copy_5" := rfl

theorem candidateSecond_active_source : StageSources.candidateStages[31]! =
    code 32 "r31" (activeExpr "r31" "candidate_vge_1") "candidate_vbitwise_not_1" := rfl

theorem candidateSecond_mask_source : StageSources.candidateStages[32]! =
    code 512 "r32" (maskExpr "r32" "candidate_vto_copy_5" "candidate_vbitwise_not_1") "candidate_vmul_7" := rfl

#axiomsClean originalFirst_gate_source
#axiomsClean originalFirst_present_source
#axiomsClean originalFirst_active_source
#axiomsClean originalFirst_mask_source
#axiomsClean originalSecond_gate_source
#axiomsClean originalSecond_present_source
#axiomsClean originalSecond_active_source
#axiomsClean originalSecond_mask_source
#axiomsClean candidateFirst_gate_source
#axiomsClean candidateFirst_present_source
#axiomsClean candidateFirst_active_source
#axiomsClean candidateFirst_mask_source
#axiomsClean candidateSecond_gate_source
#axiomsClean candidateSecond_present_source
#axiomsClean candidateSecond_active_source
#axiomsClean candidateSecond_mask_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Routing
