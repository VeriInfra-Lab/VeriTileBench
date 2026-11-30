import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.PrepareScores
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CertifiedStage

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.WitnessMath

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord)
open CounterexampleWords

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def groupRow : Nat := 4
def observedExpert : Fin 16 := 2
def outputLane : Fin 512 := 66

def groupSize : Int := 8
def combinedSize : Int := 18

def divisor (candidate : Bool) : Int :=
  if candidate then (groupSize * 2) * combinedSize else (groupSize * 2) * groupSize

def sourceScale (candidate : Bool) : F32 :=
  FP.mul .ieeeValue (FP.div .ieeeValue (fp32 1) (integerWord (divisor candidate)).f32)
    (fp32 (52 / 25))

theorem merged_int (expert : Nat) :
    (count Bool.false expert : Int) + count Bool.true expert = (counts expert : Int) := by
  simp only [counts, Int.natCast_add]

theorem repr_count : ∀ expert : Fin 16,
    (integerWord (counts expert.val)).f32 = fp32 (counts expert.val) := by
  decide +kernel

theorem repr_two : (integerWord 2).f32 = fp32 2 := by decide +kernel

theorem scale_true : sourceScale Bool.true = FP.mul .ieeeValue (fp32 (1 / 288)) (fp32 (52 / 25)) := by
  decide +kernel

theorem scale_false : sourceScale Bool.false = FP.mul .ieeeValue (fp32 (1 / 128)) (fp32 (52 / 25)) := by
  decide +kernel

theorem scale_identity (candidate : Bool) :
    FP.mul .ieeeValue (fp32 1) (sourceScale candidate) = sourceScale candidate := by
  cases candidate <;> decide +kernel

theorem final_coefficient (candidate : Bool) (expert : Nat) :
    FP.mul .ieeeValue (sourceScale candidate)
      (if candidate then candidateWeight expert else originalWeight expert) =
        coefficient candidate expert := by
  cases candidate
  · simp only [scale_false, coefficient, Bool.false_eq_true, if_false]
  · simp only [scale_true, coefficient, if_true]

theorem masked_coefficient (candidate : Bool) (expert : Fin 16) :
    FP.mul .ieeeValue (coefficient candidate expert.val)
      (if active Bool.true groupRow then fp32 1 else fp32 0) =
        coefficient candidate expert.val := by
  have all : ∀ e : Fin 16, FP.mul .ieeeValue (coefficient candidate e.val)
      (if active Bool.true groupRow then fp32 1 else fp32 0) = coefficient candidate e.val := by
    cases candidate <;> decide +kernel
  exact all expert

def firstQuotient (expert : Nat) : F32 :=
  FP.div .ieeeValue (sigmoid groupRow expert) (PrepareScores.denominatorAt groupRow)

def secondQuotient (expert : Nat) : F32 :=
  FP.div .ieeeValue (firstQuotient expert) (PrepareScores.denominatorAt groupRow)

def negativeTerm (candidate : Bool) (expert : Nat) : F32 :=
  FP.mul .ieeeValue (coefficient candidate expert).neg (secondQuotient expert)

def directTerm (candidate : Bool) (expert : Nat) : F32 :=
  FP.div .ieeeValue (coefficient candidate expert) (PrepareScores.denominatorAt groupRow)

def combinedDerivative (candidate : Bool) (expert : Nat) : F32 :=
  FP.add .ieeeValue (directTerm candidate expert) (sum16 (negativeTerm candidate))

def backwardValue (candidate : Bool) (expert : Nat) : F32 :=
  let p := sigmoid groupRow expert
  FP.mul .ieeeValue (FP.mul .ieeeValue (combinedDerivative candidate expert) p)
    (FP.sub .ieeeValue (fp32 1) p)

theorem observed_index : outputLane.val = groupRow * 16 + observedExpert.val := rfl

theorem witness_word (candidate : Bool) :
    FP.cast .bf16 .ieeeValue (backwardValue candidate observedExpert.val) = gradient candidate := rfl

#axiomsClean scale_true
#axiomsClean scale_false
#axiomsClean masked_coefficient
#axiomsClean witness_word

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.WitnessMath
