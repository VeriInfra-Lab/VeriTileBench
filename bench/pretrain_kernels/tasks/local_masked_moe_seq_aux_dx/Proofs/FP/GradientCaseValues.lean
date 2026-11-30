import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.TailInputs
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.GradientReductionOutput
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ModelReadback

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness
  (originalCoefficient candidateCoefficient)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

def rowDivisor : FP.Value .fp32 := Normalize.denominatorAt 24

theorem rowDivisor_eq : rowDivisor = Normalize.denominatorAt 24 := rfl

def rowCoefficient (f : Nat → FP.Value .fp32) (i : Nat) : FP.Value .fp32 :=
  FP.mul .ieeeValue (f (expertCount (i % 16))) (integerWord 1).f32

def firstDivide (i : Nat) : FP.Value .fp32 :=
  FP.div .ieeeValue (witnessSigmoid i) rowDivisor

def secondDivide (i : Nat) : FP.Value .fp32 :=
  FP.div .ieeeValue (firstDivide i) rowDivisor

def negativeProduct (f : Nat → FP.Value .fp32) (i : Nat) : FP.Value .fp32 :=
  FP.mul .ieeeValue (rowCoefficient f i).neg (secondDivide i)

def directDivide (f : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  FP.div .ieeeValue (rowCoefficient f 384) rowDivisor

def combinedGradient (f : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  FP.add .ieeeValue (directDivide f) (orderedRowSum 24 (negativeProduct f))

def sigmoidDerivative (f : Nat → FP.Value .fp32) : FP.Value .fp32 :=
  let sigmoid := witnessSigmoid 384
  FP.mul .ieeeValue (FP.mul .ieeeValue (combinedGradient f) sigmoid)
    (FP.sub .ieeeValue (integerWord 1).f32 sigmoid)

def gradientWord (f : Nat → FP.Value .fp32) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (sigmoidDerivative f)

theorem gradient_words :
    gradientWord originalCoefficient = FP.Value.ofBits .bf16 0x0000 ∧
    gradientWord candidateCoefficient = FP.Value.ofBits .bf16 0x3191 := by
  decide +kernel

theorem active_row : Routing.active 24 = Bool.true := by decide +kernel

theorem row_lane_index (i : Nat) (inside : 384 ≤ i ∧ i < 400) :
    i / 16 % 32 = 24 := by omega

#axiomsClean gradient_words
#axiomsClean active_row
#axiomsClean row_lane_index

end

end VeriTile.Triton.FP.MaskedSeqAuxBackward.Tail
