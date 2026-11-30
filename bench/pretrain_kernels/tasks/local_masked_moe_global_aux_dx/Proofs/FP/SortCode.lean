import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRegisters

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort (Regions)

noncomputable section
set_option maxRecDepth 16000

def rankSetupCode (stem : String) (d : Regions) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.nat [512] (reg stem .rowIndex) (ComputeExpr.alg (Op.arange 512)),
    ComputeStmt.assign TileDType.nat [16] (reg stem .lane) (ComputeExpr.alg (Op.arange 16)),
    ComputeStmt.assign TileDType.real [512, 16] (reg stem .rowValues)
      (ComputeExpr.compute
        (ComputeOp.load ComputeDType.fp32
          (MemAccess.region (Region.cast d.clean)
            (Op.add NumericDType.nat Broadcast.nil.consL.consR
              (Op.mul NumericDType.nat Broadcast.scalarR
                (Op.mod IntegralDType.nat Broadcast.scalarR
                  (Op.div NumericDType.nat Broadcast.scalarR
                    (Op.expandDim ⟨1, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_9⟩
                      (Op.ref TileDType.nat [512] (reg stem .rowIndex)))
                    (Op.constNat 16))
                  (Op.constNat 32))
                (Op.constNat 16))
              (Op.mod IntegralDType.nat Broadcast.scalarR
                (Op.expandDim ⟨0, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_3⟩
                  (Op.ref TileDType.nat [16] (reg stem .lane)))
                (Op.constNat 16))))
          MaskOpt.none)),
    ComputeStmt.assign TileDType.int [512, 16] (reg stem .rank)
      (ComputeExpr.alg (Op.full [512, 16] (Op.constInt (Int.ofNat 0))))]

def rankStepCode (stem : String) (d : Regions) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.real [512, 1] (reg stem .otherValue)
      (ComputeExpr.compute
        (ComputeOp.load ComputeDType.fp32
          (MemAccess.region (Region.cast d.clean)
            (Op.add NumericDType.nat Broadcast.scalarR
              (Op.mul NumericDType.nat Broadcast.scalarR
                (Op.mod IntegralDType.nat Broadcast.scalarR
                  (Op.div NumericDType.nat Broadcast.scalarR
                    (Op.expandDim ⟨1, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_9⟩
                      (Op.ref TileDType.nat [512] (reg stem .rowIndex)))
                    (Op.constNat 16))
                  (Op.constNat 32))
                (Op.constNat 16))
              (Op.mod IntegralDType.nat Broadcast.nil (Op.ref TileDType.nat [] (reg stem .other)) (Op.constNat 16))))
          MaskOpt.none)),
    ComputeStmt.assign TileDType.bool [512, 1] (reg stem .otherNaN)
      (ComputeExpr.alg
        (Op.ne ComparableDType.real Broadcast.nil.consSame.consSame (Op.ref TileDType.real [512, 1] (reg stem .otherValue))
          (Op.ref TileDType.real [512, 1] (reg stem .otherValue)))),
    ComputeStmt.assign TileDType.bool [512, 16] (reg stem .rowNaN)
      (ComputeExpr.alg
        (Op.ne ComparableDType.real Broadcast.nil.consSame.consSame (Op.ref TileDType.real [512, 16] (reg stem .rowValues))
          (Op.ref TileDType.real [512, 16] (reg stem .rowValues)))),
    ComputeStmt.assign TileDType.bool [512, 16] (reg stem .strict)
      (ComputeExpr.alg
        (Op.boolOr Broadcast.nil.consSame.consSame
          (Op.boolAnd Broadcast.nil.consL.consSame (Op.ref TileDType.bool [512, 1] (reg stem .otherNaN))
            (Op.ref TileDType.bool [512, 16] (reg stem .rowNaN)).boolNot)
          (Op.boolAnd Broadcast.nil.consSame.consSame
            (Op.boolAnd Broadcast.nil.consL.consSame (Op.ref TileDType.bool [512, 1] (reg stem .otherNaN)).boolNot
              (Op.ref TileDType.bool [512, 16] (reg stem .rowNaN)).boolNot)
            (Op.gt ComparableDType.real Broadcast.nil.consL.consSame (Op.ref TileDType.real [512, 1] (reg stem .otherValue))
              (Op.ref TileDType.real [512, 16] (reg stem .rowValues)))))),
    ComputeStmt.assign TileDType.bool [512, 16] (reg stem .equal)
      (ComputeExpr.alg
        (Op.boolOr Broadcast.nil.consSame.consSame
          (Op.boolAnd Broadcast.nil.consL.consSame (Op.ref TileDType.bool [512, 1] (reg stem .otherNaN))
            (Op.ref TileDType.bool [512, 16] (reg stem .rowNaN)))
          (Op.eq ComparableDType.real Broadcast.nil.consL.consSame (Op.ref TileDType.real [512, 1] (reg stem .otherValue))
            (Op.ref TileDType.real [512, 16] (reg stem .rowValues))))),
    ComputeStmt.assign TileDType.int [512, 16] (reg stem .rank)
      (ComputeExpr.alg
        (Op.add NumericDType.int Broadcast.nil.consSame.consSame (Op.ref TileDType.int [512, 16] (reg stem .rank))
          ((Op.boolOr Broadcast.nil.consSame.consSame (Op.ref TileDType.bool [512, 16] (reg stem .strict))
                (Op.boolAnd Broadcast.nil.consSame.consR (Op.ref TileDType.bool [512, 16] (reg stem .equal))
                  (Op.lt ComparableDType.nat Broadcast.scalarL (Op.ref TileDType.nat [] (reg stem .other))
                    (Op.expandDim ⟨0, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_3⟩
                      (Op.ref TileDType.nat [16] (reg stem .lane)))))).where
            ((Op.full [] (Op.constInt (Int.ofNat 1))).broadcast [512, 16])
            ((Op.full [] (Op.constInt (Int.ofNat 0))).broadcast [512, 16]))))]

def cutSetupCode (stem : String) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.bool [512, 16] (reg stem .selected)
      (ComputeExpr.alg
        (Op.eq ComparableDType.int Broadcast.nil.consR.consSame (Op.ref TileDType.int [512, 16] (reg stem .rank))
          (Op.expandDim ⟨1, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_9⟩
              (Op.mod IntegralDType.nat Broadcast.scalarR (Op.ref TileDType.nat [512] (reg stem .rowIndex))
                (Op.constNat 16))).castNatToInt)),
    ComputeStmt.assign TileDType.int [512] (reg stem .value) (ComputeExpr.alg (Op.full [512] (Op.constInt (Int.ofNat 0))))]

def cutStepCode (stem : String) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.int [512] (reg stem .value)
      (ComputeExpr.alg
        (Op.add NumericDType.int Broadcast.nil.consSame (Op.ref TileDType.int [512] (reg stem .value))
          (Op.reduceSumBool ⟨1, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_10⟩ «false»
              (Op.boolAnd Broadcast.nil.consSame.consR (Op.ref TileDType.bool [512, 16] (reg stem .selected))
                (Op.gt ComparableDType.nat Broadcast.scalarR
                  (Op.expandDim ⟨0, Bench.PretrainKernels.local_masked_moe_global_aux_dx.Kernels.original._proof_3⟩
                    (Op.ref TileDType.nat [16] (reg stem .lane)))
                  (Op.ref TileDType.nat [] (reg stem .cutoff))))).castNatToInt))]

def publishIndicesCode (stem : String) (d : Regions) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.int [512] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.int [512] (reg stem .value))),
    ComputeStmt.store TileDType.int [512]
      (MemAccess.region (Region.cast d.index) (Op.ref TileDType.nat [512] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.int [512] (reg stem .value))) MaskOpt.none]

def publishValuesCode (stem : String) (d : Regions) : List ComputeStmt :=
  [ComputeStmt.assign TileDType.real [512] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.load ComputeDType.fp32
          (MemAccess.region (Region.cast d.clean)
            (Op.add NumericDType.nat Broadcast.nil.consSame
              (Op.mul NumericDType.nat Broadcast.scalarR
                (Op.mod IntegralDType.nat Broadcast.scalarR
                  (Op.div NumericDType.nat Broadcast.scalarR (Op.ref TileDType.nat [512] (reg stem .rowIndex)) (Op.constNat 16))
                  (Op.constNat 32))
                (Op.constNat 16))
              (Op.mod IntegralDType.nat Broadcast.scalarR
                (Op.mod IntegralDType.int Broadcast.nil.consSame (Op.ref TileDType.int [512] (reg stem .value))
                    (Op.full [512] (Op.constInt (Int.ofNat 4294967296)))).castIntToNat
                (Op.constNat 16))))
          MaskOpt.none)),
    ComputeStmt.assign TileDType.real [512] (reg stem .value)
      (ComputeExpr.compute
        (ComputeOp.alg ComputeDType.fp32
          (Op.castFloat FloatDType.real FloatDType.real (Op.ref TileDType.real [512] (reg stem .value))))),
    ComputeStmt.assign TileDType.real [512] (reg stem .value) (ComputeExpr.alg (Op.ref TileDType.real [512] (reg stem .value))),
    ComputeStmt.store TileDType.real [512]
      (MemAccess.region (Region.cast d.value) (Op.ref TileDType.nat [512] (reg stem .rowIndex)))
      (ComputeExpr.alg (Op.ref TileDType.real [512] (reg stem .value))) MaskOpt.none]

def rankLoop (stem : String) (d : Regions) : ComputeStmt :=
  .forRangeDyn (reg stem .other) (.constNat 0) (.constNat 16) (.constNat 1) (rankStepCode stem d)

def cutLoop (stem : String) : ComputeStmt :=
  .forRangeDyn (reg stem .cutoff) (.constNat 0) (.constNat 16) (.constNat 1) (cutStepCode stem)

def sortCommon (stem : String) (d : Regions) : List ComputeStmt :=
  rankSetupCode stem d ++ [rankLoop stem d] ++ cutSetupCode stem ++ [cutLoop stem]

def valueCode (stem : String) (d : Regions) : List ComputeStmt :=
  sortCommon stem d ++ publishValuesCode stem d

def indexCode (stem : String) (d : Regions) : List ComputeStmt :=
  sortCommon stem d ++ publishIndicesCode stem d

def originalFirstRegions : Regions := ⟨"vwhere", "vsort_value", "vsort_index"⟩

theorem originalFirst_value_source : StageSources.originalStages[11]! =
    valueCode "r11" originalFirstRegions := rfl

theorem originalFirst_index_source : StageSources.originalStages[12]! =
    indexCode "r12" originalFirstRegions := rfl

def originalSecondRegions : Regions := ⟨"vwhere_1", "vsort_1_value", "vsort_1_index"⟩

theorem originalSecond_value_source : StageSources.originalStages[26]! =
    valueCode "r26" originalSecondRegions := rfl

theorem originalSecond_index_source : StageSources.originalStages[27]! =
    indexCode "r27" originalSecondRegions := rfl

def candidateFirstRegions : Regions := ⟨"candidate_vwhere", "candidate_vsort_value", "candidate_vsort_index"⟩

theorem candidateFirst_value_source : StageSources.candidateStages[11]! =
    valueCode "r11" candidateFirstRegions := rfl

theorem candidateFirst_index_source : StageSources.candidateStages[12]! =
    indexCode "r12" candidateFirstRegions := rfl

def candidateSecondRegions : Regions := ⟨"candidate_vwhere_1", "candidate_vsort_1_value", "candidate_vsort_1_index"⟩

theorem candidateSecond_value_source : StageSources.candidateStages[26]! =
    valueCode "r26" candidateSecondRegions := rfl

theorem candidateSecond_index_source : StageSources.candidateStages[27]! =
    indexCode "r27" candidateSecondRegions := rfl

#axiomsClean originalFirst_value_source
#axiomsClean originalFirst_index_source
#axiomsClean originalSecond_value_source
#axiomsClean originalSecond_index_source
#axiomsClean candidateFirst_value_source
#axiomsClean candidateFirst_index_source
#axiomsClean candidateSecond_value_source
#axiomsClean candidateSecond_index_source

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution
