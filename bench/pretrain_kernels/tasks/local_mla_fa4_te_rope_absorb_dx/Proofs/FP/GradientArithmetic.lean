import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.NumericalModel
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.GradientArithmetic
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals half32 two32)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile with_origin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos)
open NumericalModel (scoreOperand model base)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

private theorem addFixed (rest : Algebra Word) : withBf16Add (scoreOperand rest) = scoreOperand rest := by
  unfold scoreOperand local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceDonor local_mla_fa4_te_rope_nonabsorb_wgrad.Models.angles
    profile with_origin withSincos base withBf16Add withBf16Negate withLiterals
  congr 1
  funext p d op a b
  cases d <;> cases op <;> first | rfl | simp

private theorem negFixed (rest : Algebra Word) : withBf16Negate (scoreOperand rest) = scoreOperand rest := by
  unfold scoreOperand local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceDonor local_mla_fa4_te_rope_nonabsorb_wgrad.Models.angles
    profile with_origin withSincos base withBf16Add withBf16Negate withLiterals
  congr 1
  funext p op x
  cases op <;> first | rfl | (rename_i dtype; cases dtype <;> rfl)

private theorem litFixed (rest : Algebra Word) : withLiterals (scoreOperand rest) = scoreOperand rest := by
  unfold withLiterals scoreOperand local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceDonor local_mla_fa4_te_rope_nonabsorb_wgrad.Models.angles
    profile with_origin withSincos base withBf16Add withBf16Negate local_mla_fa4_hd256_absorb_dx.GradientModel.withLiterals
  congr 1
  funext p d x
  by_cases neg : x = -0.5
  · subst x
    norm_num
  · by_cases two : x = 2.0
    · subst x
      norm_num <;> exact congrArg store32 (by decide +kernel : two32 = FP.round .fp32 .ieeeValue 2)
    · simp only [neg, two, if_false]

theorem basic (rest : Algebra Word) : local_mla_fa4_absorb_dx.CandidateScores.backend
    (withBf16Add (withBf16Negate (scoreOperand rest))) = model rest := by
  rw [negFixed, addFixed, NumericalModel.scores]

theorem rms (rest : Algebra Word) : local_mla_fa4_hd256_absorb_dx.GradientModel.candidate (scoreOperand rest) = model rest := by
  change local_mla_fa4_absorb_dx.CandidateScores.backend (withBf16Add (withBf16Negate (withLiterals (scoreOperand rest)))) = _
  rw [litFixed, basic]
#axiomsClean basic
#axiomsClean rms
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_dx.GradientArithmetic
