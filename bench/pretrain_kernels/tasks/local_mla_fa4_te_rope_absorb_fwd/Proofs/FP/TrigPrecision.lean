import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.TrigPrecision

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16 minus16 minus64)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf)

noncomputable section

theorem unit_literal (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real 1.0 = store32 one32 := by
  simp [model, FP.NonAbsorbWideScore.arithmetic, FP.NonAbsorbWideScore.elementary,
    FP.NonAbsorbWideScore.literals, FP.FA4MLA.arithmetic, FP.FA4MLA.elementary,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.model,
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.scalar,
    FP.PermuteProbabilityPair.model, FP.PermutePair.profile] <;> norm_num

theorem narrow_zero (rest : Algebra Word) :
    Cell.mk .bf16 ((model rest).cast none .real .bf16 (store32 zero32)) = bf plus16 := by
  change Cell.mk .bf16
    (if (0 : BitVec 64) = minus64 then store16 minus16
      else store16 (FP.cast .bf16 .ieeeValue zero32)) = bf plus16
  rw [if_neg (show (0 : BitVec 64) ≠ minus64 by decide +kernel)]
  exact congrArg bf (by decide +kernel)

#axiomsClean unit_literal
#axiomsClean narrow_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.TrigPrecision
