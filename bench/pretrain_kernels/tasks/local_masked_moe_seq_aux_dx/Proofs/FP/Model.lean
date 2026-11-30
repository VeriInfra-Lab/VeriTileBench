import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.ScaleWords
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Words

namespace VeriTile.Triton.FP.MaskedSeqAuxBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels.local_masked_moe_seq_aux_dx.GradientWitness (roundNormal)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Round nonnegative normal binary64 values with nearest-even ties. Zero is
also supported. The sequence count and its reciprocals lie in this range. -/
def encodeBinary64 (value : Rat) : Option Float64Bits :=
  if value == 0 then some ⟨0⟩
  else if value < 0 then none
  else
    let estimate : Int := (value.num.natAbs.log2 : Int) - value.den.log2
    let exponent := if value < FP.pow2 estimate then estimate - 1 else estimate
    let spacing := FP.pow2 (exponent - 52)
    let scaled := roundNormal (exponent - 52) value / spacing
    let significand := scaled.num.natAbs / scaled.den
    let carry := significand ≥ 2 ^ 53
    let significand := if carry then significand / 2 else significand
    let exponent := exponent + (if carry then 1 else 0)
    if exponent < -1022 || 1023 < exponent then none
    else some ⟨BitVec.ofNat 64 ((exponent + 1023).toNat * 2 ^ 52 + significand - 2 ^ 52)⟩

def readBinary64 (x : Float64Bits) : Option Rat :=
  if x.bits == 0 then some 0 else x.decodeRat

def storeBinary64 (value : Rat) : Option Word := do
  let raw ← encodeBinary64 value
  let rounded ← readBinary64 raw
  return ⟨FP.round .bf16 .ieeeValue rounded, FP.round .fp32 .ieeeValue rounded, raw.bits⟩

def binary64 (op : Binary) (a b : Word) : Option Word := do
  let x ← readBinary64 ⟨a.binary64⟩
  let y ← readBinary64 ⟨b.binary64⟩
  match op with
  | .mul => storeBinary64 (x * y)
  | .div => if y = 0 then none else storeBinary64 (x / y)
  | .max => storeBinary64 (max x y)
  | _ => none

def integerWord (i : Int) : Word :=
  (storeBinary64 (i : Rat)).getD (store32 (FP.round .fp32 .ieeeValue i))

def literalModel (rest : Algebra Word) (p : Option ComputeDType) (d : FloatDType) (x : ℝ) : Word :=
  if x = 1 then integerWord 1
  else if x = 2 then integerWord 2
  else if x = 4 then integerWord 4
  else if x = 8 then integerWord 8
  else if x = 0.01625 then store32 (FP.round .fp32 .ieeeValue (13 / 800))
  else if x = 2.08 then store32 (FP.round .fp32 .ieeeValue (52 / 25))
  else if x = 0.00000000000000000001 then
    store32 (FP.round .fp32 .ieeeValue (1 / 100000000000000000000))
  else rest.literal p d x

/-- Ordered FP32 reductions and the binary64 operations used by the count. -/
def arithmeticModel (rest : Algebra Word) : Algebra Word :=
  let base := PermuteProbabilityPair.model rest
  {
    base with
    literal := literalModel base
    fromInt := fun _ => integerWord
    fromNat := fun _ n => integerWord n
    fp32Bits := fun bits => store32 (FP.Value.ofBits .fp32 bits.bits.toNat)
    binary := fun p d op a b =>
      if p = some .fp64 then (binary64 op a b).getD (base.binary p d op a b)
      else base.binary p d op a b
    unary := fun p op a =>
      match op with
      | .neg .bf16 => store16 a.bf.neg
      | .neg .real | .neg .fp32 => store32 a.f32.neg
      | _ => base.unary p op a
    reduceSumTyped := fun p dtype {shape} =>
      match dtype with
      | .fp32 => fun ax keep values => some (PermuteProbabilityPair.reduceSum ax keep values)
      | .real => fun ax keep values => some (PermuteProbabilityPair.reduceSum ax keep values)
      | .fp16 => base.reduceSumTyped p .fp16 (shape := shape)
      | .bf16 => base.reduceSumTyped p .bf16 (shape := shape)
      | .f8e4 => base.reduceSumTyped p .f8e4 (shape := shape)
      | .f8e5 => base.reduceSumTyped p .f8e5 (shape := shape)
  }

/-- Both source programs use the same arithmetic and certified sigmoid. -/
def model (rest : Algebra Word) : Algebra Word :=
  withWitnessSigmoid (arithmeticModel rest)

theorem load_fp32 (rest : Algebra Word) (x : Word) : (model rest).fp32Load x = x := rfl

theorem cast_real_identity (rest : Algebra Word) (p : Option ComputeDType) (x : Word) :
    (model rest).cast p .real .real x = x := by
  simp [model, arithmeticModel, withWitnessSigmoid, PermuteProbabilityPair.model, PermutePair.profile,
    PermutePair.castZero]

theorem binary64_six_steps :
    let inverse := binary64 .div (integerWord 1) (integerWord 6)
    let scaled := inverse.bind (fun value => binary64 .mul value (integerWord 8))
    let squared := scaled.bind (fun value => binary64 .mul value value)
    inverse.map Word.binary64 = some 0x3fc5555555555555 ∧
    scaled.map Word.binary64 = some 0x3ff5555555555555 ∧
    squared.map Word.binary64 = some 0x3ffc71c71c71c71c := by
  decide +kernel

#axiomsClean load_fp32
#axiomsClean cast_real_identity
#axiomsClean binary64_six_steps

end
end VeriTile.Triton.FP.MaskedSeqAuxBackward
