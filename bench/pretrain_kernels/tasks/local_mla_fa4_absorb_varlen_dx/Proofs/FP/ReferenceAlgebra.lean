import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_dx.Proofs.FP.Source
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic)
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity positiveInfinity)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
open VeriTile.Triton.FP.FA4Shape
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

theorem model_compatible (rest : Algebra Word) :
    AbsorbDX.model (NonAbsorbWideScore.arithmetic (primitive rest)) = backend rest := by
  change _ = NonAbsorbWideScore.model (primitive rest)
  unfold AbsorbDX.model NonAbsorbWideScore.model
  apply congrArg VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model
  unfold PermuteProbabilityPair.model PermutePair.profile
  dsimp only
  congr 1
  case e_literal =>
    funext p d x
    by_cases h : x = 0
    · subst x
      simp [NonAbsorbWideScore.arithmetic, NonAbsorbWideScore.elementary, NonAbsorbWideScore.literals,
        FA4MLA.arithmetic, FA4MLA.elementary, PermuteProbabilityPair.model, PermutePair.profile]
    · rw [if_neg h]
      rfl
  case e_binary =>
    funext p d op a b
    cases d <;> cases op <;> rfl
  case e_unary =>
    funext p op a
    cases op <;> try rfl
    by_cases h : a.f32 = zero32
    · have hn : zero32.isNaN = Bool.false := by decide +kernel
      have hl : zero32 ≠ negativeInfinity := by decide +kernel
      have hu : zero32 ≠ positiveInfinity := by decide +kernel
      simp [NonAbsorbWideScore.arithmetic, NonAbsorbWideScore.elementary, FA4MLA.arithmetic,
        FA4MLA.elementary, PermuteProbabilityPair.model, NonAbsorbWideScore.witnessRest,
        h, hn, hl]
    · rw [if_neg h]
      rfl
  case e_cast =>
    funext p src dst a
    cases src <;> cases dst <;> rfl

#axiomsClean model_compatible

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferenceAlgebra

