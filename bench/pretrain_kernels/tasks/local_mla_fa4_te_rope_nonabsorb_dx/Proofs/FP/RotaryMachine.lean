import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.Models
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.AdjointModel
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleCast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (mapped_literals square32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)


open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Negate)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals half32 two32)
open VeriTile.Triton.FP.PermutePair (store16 store32)

open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)

noncomputable section
abbrev configured (rest : Algebra Word) := withBf16Negate (withLiterals (withBf16Sums rest))
abbrev machine (rest : Algebra Word) := Models.candidateBackend (configured rest)

theorem bf16_negate (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (machine rest).unary p (.neg .bf16) w = store16 w.bf.neg := rfl

theorem bf16_add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .add a b = store16 (FP.add .ieeeValue a.bf b.bf) := rfl

theorem bf16_mul (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .bf16 .mul a b = store16 (FP.mul .ieeeValue a.bf b.bf) := rfl

abbrev profile (rest : Algebra Word) :=
  primitive (withKeyWidth (Models.candidateSeed (configured rest)))

theorem literal_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 0.0 = store32 zero32 :=
  (mapped_literals (profile rest) p).2.2.2.2.2.2.2.2.2

theorem typed_zero (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).cast p .real .bf16 ((machine rest).literal p .real 0.0) = store16 plus16 := by
  rw [literal_zero]
  change store16 (FP.cast .bf16 .ieeeValue zero32) = _
  exact congrArg store16 (by decide +kernel)

theorem sum_bf16 (rest : Algebra Word) (p : Option ComputeDType) {shape : TileShape}
    (ax : Fin shape.length) (keep : Bool) (v : Values Word .bf16 shape) :
    (machine rest).reduceSumTyped p .bf16 ax keep v =
      some (fun out => store16 ((List.finRange (TileShape.axisDim shape ax)).foldl
        (fun acc lane => FP.add .ieeeValue acc (v (reduceIndex ax keep out lane)).bf) plus16)) := rfl

theorem literal_width (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 256.0 = store32 square32 :=
  (mapped_literals (profile rest) p).2.2.2.2.2.1

private theorem rms_literals (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real (-0.5) = store32 half32.neg ∧
    (machine rest).literal p .real 2.0 = store32 two32 := by
  norm_num [machine, profile, configured, Models.candidateBackend, Models.candidateSeed,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.backend,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive,
    local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos,
    local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile,
    local_mla_fa4_te_rope_absorb_fwd.AngleWords.with_origin,
    local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest,
    VeriTile.Triton.FP.HD256NonAbsorbScore.projectionRest,
    local_mla_fa4_hd256_absorb_dx.Arithmetic.withBf16Add,
    withBf16Sums, withBf16Negate, withLiterals, withKeyWidth,
    FP.NonAbsorbWideScore.model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, FP.NonAbsorbWideScore.witnessRest, FP.FA4MLA.arithmetic,
    FP.FA4MLA.elementary, FP.PermuteProbabilityPair.model, FP.PermutePair.profile,
    local_triton_router_cast.SourceGraph.Graph.model, local_triton_router_cast.SourceGraph.Graph.scalar] <;>
    exact congrArg store32 (show FP.round .fp32 .ieeeValue 2 = two32 by decide +kernel)

theorem literal_negative_half (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real (-0.5) = store32 half32.neg := (rms_literals rest p).1

theorem literal_two (rest : Algebra Word) (p : Option ComputeDType) :
    (machine rest).literal p .real 2.0 = store32 two32 := (rms_literals rest p).2

theorem fp32_load (rest : Algebra Word) (w : Word) : (machine rest).fp32Load w = w := rfl

theorem fp32_cast (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (machine rest).cast p .real .real w = w := rfl

theorem widen (rest : Algebra Word) (p : Option ComputeDType) (w : Word) :
    (machine rest).cast p .bf16 .real w = store32 (FP.cast .fp32 .ieeeValue w.bf) := rfl

theorem narrow (rest : Algebra Word) (p : Option ComputeDType) (w : FP.Value .fp32) :
    (machine rest).cast p .real .bf16 (store32 w) = store16 (FP.cast .bf16 .ieeeValue w) :=
  local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.exact_narrow
    (withKeyWidth (Models.candidateSeed (configured rest))) p w

theorem multiply (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .mul a b = store32 (FP.mul .ieeeValue a.f32 b.f32) := rfl

theorem add (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .add a b = store32 (FP.add .ieeeValue a.f32 b.f32) := rfl

theorem divide (rest : Algebra Word) (p : Option ComputeDType) (a b : Word) :
    (machine rest).binary p .real .div a b = store32 (FP.div .ieeeValue a.f32 b.f32) := rfl

#axiomsClean literal_width
#axiomsClean rms_literals
#axiomsClean typed_zero
#axiomsClean sum_bf16

set_option maxRecDepth 24000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine
