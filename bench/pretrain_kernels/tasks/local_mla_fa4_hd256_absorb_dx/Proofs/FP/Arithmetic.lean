import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.Arithmetic

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

noncomputable section

/-- Give both executions the same IEEE BF16 addition at their residual sums. -/
def withBf16Add (rest : Algebra Word) : Algebra Word :=
  { rest with
    binary := fun precision dtype op a b =>
      match dtype, op with
      | .bf16, .add => store16 (FP.add .ieeeValue a.bf b.bf)
      | _, _ => rest.binary precision dtype op a b }

theorem bf16_add (rest : Algebra Word) (precision : Option ComputeDType) (a b : Word) :
    (arithmetic (withBf16Add rest)).binary precision .bf16 .add a b =
      store16 (FP.add .ieeeValue a.bf b.bf) := rfl

/-- Give the explicit BF16 negation in both rotary gradients its IEEE sign change. -/
def withBf16Negate (rest : Algebra Word) : Algebra Word :=
  { rest with
    unary := fun precision op a =>
      match op with
      | .neg .bf16 => store16 a.bf.neg
      | _ => rest.unary precision op a }

theorem bf16_negate (rest : Algebra Word) (precision : Option ComputeDType) (a : Word) :
    (arithmetic (withBf16Add (withBf16Negate rest))).unary precision (.neg .bf16) a =
      store16 a.bf.neg := rfl

#axiomsClean bf16_add
#axiomsClean bf16_negate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.Arithmetic
