import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.RotaryArithmetic

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16 minus64)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (mapped_literals one16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open Arithmetic (withBf16Add withBf16Negate)

noncomputable section

abbrev machine (rest : Algebra Word) := backend (withBf16Add (withBf16Negate rest))

private abbrev numerical (rest : Algebra Word) :=
  VeriTile.Triton.FP.NonAbsorbWideScore.witnessRest
    (withKeyWidth (local_mla_fa4_absorb_sink_fwd.Model.before_key_width
      (withBf16Sums (withLog (withBf16Add (withBf16Negate rest))))))

theorem literal_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 0.0 = store32 zero32 :=
  (mapped_literals (numerical rest) p).2.2.2.2.2.2.2.2.2

theorem literal_one (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 1.0 = store32 one32 :=
  (mapped_literals (numerical rest) p).2.2.1

theorem cast_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).cast p .real .bf16 (store32 zero32) = store16 plus16 := by
  change (if (0 : BitVec 64) = minus64 then store16 minus16
    else store16 (FP.cast .bf16 .ieeeValue zero32)) = _
  rw [if_neg (by decide +kernel : (0 : BitVec 64) ≠ minus64)]
  exact congrArg store16 (show FP.cast .bf16 .ieeeValue zero32 = plus16 by decide +kernel)

theorem cast_one (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).cast p .real .bf16 (store32 one32) = store16 one16 := by
  change (if (0 : BitVec 64) = minus64 then store16 minus16
    else store16 (FP.cast .bf16 .ieeeValue one32)) = _
  rw [if_neg (by decide +kernel : (0 : BitVec 64) ≠ minus64)]
  exact congrArg store16 (show FP.cast .bf16 .ieeeValue one32 = one16 by decide +kernel)

theorem add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .add a b = store16 (FP.add .ieeeValue a.bf b.bf) := rfl

theorem mul (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .mul a b = store16 (FP.mul .ieeeValue a.bf b.bf) := rfl

theorem neg (rest : Algebra Word) (p : Option ComputeDType) (a : Word) :
    (machine rest).unary p (.neg .bf16) a = store16 a.bf.neg := rfl

theorem word_bf16 (v : FP.Value .bf16) : (store16 v).bf = v := rfl

theorem cast_bf16 (rest : Algebra Word) (w : Word) :
    (machine rest).cast none .bf16 .bf16 w = w := rfl

theorem mul_zero : FP.mul .ieeeValue plus16 plus16 = plus16 := by decide +kernel
theorem mul_one : FP.mul .ieeeValue plus16 one16 = plus16 := by decide +kernel
theorem mul_negative_zero : FP.mul .ieeeValue minus16 plus16 = minus16 := by decide +kernel
theorem add_zeros : FP.add .ieeeValue plus16 plus16 = plus16 := by decide +kernel
theorem add_signed_zeros : FP.add .ieeeValue plus16 minus16 = plus16 := by decide +kernel

#axiomsClean word_bf16
#axiomsClean cast_bf16
#axiomsClean mul_zero
#axiomsClean mul_one
#axiomsClean mul_negative_zero
#axiomsClean add_zeros
#axiomsClean add_signed_zeros
#axiomsClean literal_zero
#axiomsClean literal_one
#axiomsClean cast_zero
#axiomsClean cast_one
#axiomsClean add
#axiomsClean mul
#axiomsClean neg
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.RotaryArithmetic
