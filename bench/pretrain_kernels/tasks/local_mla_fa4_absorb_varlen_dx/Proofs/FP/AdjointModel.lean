import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.AdjointModel

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open VeriTile.Triton.FP.NonAbsorbWideScore (square32 mapped_literals)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth keyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals half32 two32)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)

noncomputable section
set_option maxRecDepth 25000

abbrev profile (rest : Algebra Word) :=
  withBf16Add (withBf16Negate (withLiterals (withKeyWidth (withBf16Sums rest))))

abbrev machine (rest : Algebra Word) := backend (withLog (profile rest))

theorem literal_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 0.0 = store32 zero32 :=
  (mapped_literals (primitive (withLog (profile rest))) p).2.2.2.2.2.2.2.2.2

private theorem literals (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real (-0.5) = store32 half32.neg ∧
    (machine rest).literal p .real 2.0 = store32 two32 ∧
    (machine rest).literal p .real 256.0 = store32 square32 ∧
    (machine rest).literal p .real 512.0 = store32 keyWidth := by
  norm_num [machine, profile, backend,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos,
    local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile,
    local_mla_fa4_te_rope_absorb_fwd.AngleWords.with_origin,
    withBf16Sums, withLog, withBf16Add, withBf16Negate, withLiterals, withKeyWidth,
    FP.NonAbsorbWideScore.model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, FP.NonAbsorbWideScore.witnessRest, FP.FA4MLA.arithmetic,
    FP.FA4MLA.elementary, FP.PermuteProbabilityPair.model, FP.PermutePair.profile,
    local_triton_router_cast.SourceGraph.Graph.model, local_triton_router_cast.SourceGraph.Graph.scalar] <;>
    exact congrArg store32 (show FP.round .fp32 .ieeeValue 2 = two32 by decide +kernel)

theorem literal_negative_half (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real (-0.5) = store32 half32.neg := (literals rest p).1

theorem literal_two (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 2.0 = store32 two32 := (literals rest p).2.1

theorem literal_query_width (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 256.0 = store32 square32 := (literals rest p).2.2.1

theorem literal_key_width (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 512.0 = store32 keyWidth := (literals rest p).2.2.2

theorem fp32_negate (rest : Algebra Word) (p : Option ComputeDType) (word : Word) :
    (machine rest).unary p (.neg .real) word = store32 word.f32.neg := rfl

theorem bf16_negate (rest : Algebra Word) (p : Option ComputeDType) (word : Word) :
    (machine rest).unary p (.neg .bf16) word = store16 word.bf.neg := rfl

theorem bf16_add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .add a b = store16 (FP.add .ieeeValue a.bf b.bf) := rfl

theorem bf16_mul (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .mul a b = store16 (FP.mul .ieeeValue a.bf b.bf) := rfl

theorem fp32_add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .add a b = store32 (FP.add .ieeeValue a.f32 b.f32) := rfl

theorem fp32_mul (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .mul a b = store32 (FP.mul .ieeeValue a.f32 b.f32) := rfl

theorem fp32_div (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .div a b = store32 (FP.div .ieeeValue a.f32 b.f32) := rfl

theorem widen (rest : Algebra Word) (p : Option ComputeDType) (word : Word) :
    (machine rest).cast p .bf16 .real word = store32 (FP.cast .fp32 .ieeeValue word.bf) := rfl

theorem narrow (rest : Algebra Word) (p : Option ComputeDType) (word : FP.Value .fp32) :
    (machine rest).cast p .real .bf16 (store32 word) = store16 (FP.cast .bf16 .ieeeValue word) :=
  local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.exact_narrow (withLog (profile rest)) p word

theorem sum_bf16 (rest : Algebra Word) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (v : Values Word .bf16 shape) :
    (machine rest).reduceSumTyped p .bf16 ax keep v =
      some (fun out => store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun acc lane => FP.add .ieeeValue acc (v (reduceIndex ax keep out lane)).bf) plus16)) := rfl

#axiomsClean literal_zero
#axiomsClean literal_negative_half
#axiomsClean literal_two
#axiomsClean literal_query_width
#axiomsClean literal_key_width
#axiomsClean bf16_negate
#axiomsClean bf16_add
#axiomsClean bf16_mul
#axiomsClean narrow
#axiomsClean sum_bf16

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.AdjointModel
