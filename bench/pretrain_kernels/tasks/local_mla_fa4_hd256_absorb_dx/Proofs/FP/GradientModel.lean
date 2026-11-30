import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.RotaryArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.GradientModel

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (sixteen32 inverse16 square32 one16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth normalizedGamma)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 negative32)

open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

noncomputable section

def half32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x3f000000
def two32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x40000000
def thirtyTwo32 : FP.Value .fp32 := FP.Value.ofBits .fp32 0x42000000
def inverseCube : FP.Value .fp32 := FP.Value.ofBits .fp32 0x39800000

/-- Exactly represent the finite FP32 constants used in both RMSNorm adjoints. -/
def withLiterals (rest : Algebra Word) : Algebra Word :=
  { rest with
    literal := fun precision dtype x =>
      if x = -0.5 then store32 half32.neg
      else if x = 2.0 then store32 two32
      else rest.literal precision dtype x }

abbrev candidate (rest : Algebra Word) := backend (withBf16Add (withBf16Negate (withLiterals rest)))


private theorem literals (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real 0.5 = store32 half32 ∧
    (candidate rest).literal p .real (-0.5) = store32 half32.neg ∧
    (candidate rest).literal p .real 2.0 = store32 two32 ∧
    (candidate rest).literal p .real 256.0 = store32 square32 ∧
    (candidate rest).literal p .real 512.0 = store32 keyWidth := by
  norm_num [candidate, backend, local_mla_fa4_absorb_sink_dsink.SinkPreparation.backend,
    local_mla_fa4_absorb_sink_fwd.Model.backend, local_mla_fa4_absorb_sink_fwd.Model.primitive,
    local_mla_fa4_absorb_sink_fwd.Model.before_key_width,
    local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog, withBf16Add, withBf16Negate, withLiterals,
    VeriTile.Triton.FP.HD256NonAbsorbScore.projectionRest,
    local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest,
    local_mla_fa4_absorb_fwd.NormalizationWords.withKeyWidth, withBf16Sums, NonAbsorbWideScore.model,
    NonAbsorbWideScore.witnessRest, NonAbsorbWideScore.arithmetic, NonAbsorbWideScore.elementary,
    NonAbsorbWideScore.literals, FA4MLA.arithmetic, FA4MLA.elementary,
    PermuteProbabilityPair.model, PermutePair.profile,
    local_triton_router_cast.SourceGraph.Graph.model, local_triton_router_cast.SourceGraph.Graph.scalar] <;> rfl

theorem literal_half (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real 0.5 = store32 half32 :=
  (literals rest p).1

theorem literal_negative_half (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real (-0.5) = store32 half32.neg :=
  (literals rest p).2.1

theorem literal_two (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real 2.0 = store32 two32 :=
  (literals rest p).2.2.1

theorem literal_query_width (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real 256.0 = store32 square32 :=
  (literals rest p).2.2.2.1

theorem literal_key_width (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).literal p .real 512.0 = store32 keyWidth :=
  (literals rest p).2.2.2.2

theorem negate (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (candidate rest).unary p (.neg .real) w = store32 w.f32.neg := rfl

theorem narrow_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (candidate rest).cast p .real .bf16 (store32 zero32) = store16 plus16 :=
  RotaryArithmetic.cast_zero (withLiterals rest) p

theorem word_fp32 (v : FP.Value .fp32) : (store32 v).f32 = v := rfl

theorem fp32_load (rest : Algebra Word) (w : Word) : (candidate rest).fp32Load w = w := rfl

theorem fp32_cast (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (candidate rest).cast p .real .real w = w := rfl

theorem widen (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (candidate rest).cast p .bf16 .real w = store32 (FP.cast .fp32 .ieeeValue w.bf) := rfl

theorem multiply (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (candidate rest).binary p .real .mul a b = store32 (FP.mul .ieeeValue a.f32 b.f32) := rfl

theorem add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (candidate rest).binary p .real .add a b = store32 (FP.add .ieeeValue a.f32 b.f32) := rfl

theorem divide (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (candidate rest).binary p .real .div a b = store32 (FP.div .ieeeValue a.f32 b.f32) := rfl

theorem widen_zero : FP.cast .fp32 .ieeeValue plus16 = zero32 := by decide +kernel
theorem widen_one : FP.cast .fp32 .ieeeValue one16 = one32 := by decide +kernel
theorem widen_gain : FP.cast .fp32 .ieeeValue keyLatent = normalizedGamma := by decide +kernel
theorem mul_key_gain_zero : FP.mul .ieeeValue zero32 normalizedGamma = zero32 := by decide +kernel
theorem mul_query_gain_zero : FP.mul .ieeeValue zero32 one32 = zero32 := by decide +kernel
theorem mul_sixteen_zero : FP.mul .ieeeValue zero32 sixteen32 = zero32 := by decide +kernel
theorem mul_inverse_zero : FP.mul .ieeeValue zero32 inverse16 = zero32 := by decide +kernel
theorem cube_inverse :
    FP.mul .ieeeValue (FP.mul .ieeeValue inverse16 inverse16) inverse16 = inverseCube := by decide +kernel
theorem mul_half_zero : FP.mul .ieeeValue zero32 half32.neg = negative32 := by decide +kernel
theorem mul_cube_zero : FP.mul .ieeeValue negative32 inverseCube = negative32 := by decide +kernel
theorem div_key_zero : FP.div .ieeeValue negative32 keyWidth = negative32 := by decide +kernel
theorem div_query_zero : FP.div .ieeeValue negative32 square32 = negative32 := by decide +kernel
theorem double_sixteen : FP.mul .ieeeValue sixteen32 two32 = thirtyTwo32 := by decide +kernel
theorem mul_double_zero : FP.mul .ieeeValue negative32 thirtyTwo32 = negative32 := by decide +kernel
theorem add_zeros : FP.add .ieeeValue zero32 negative32 = zero32 := by decide +kernel

#axiomsClean widen
#axiomsClean multiply
#axiomsClean add
#axiomsClean divide
#axiomsClean cube_inverse
#axiomsClean literals
#axiomsClean negate
#axiomsClean narrow_zero
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.GradientModel
