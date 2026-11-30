import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.LiteralValues

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord arithmeticModel withWitnessSigmoid literalModel)
open CounterexampleInputs (model)
open CounterexampleWords (fp32)

noncomputable section

theorem one (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real (1.0 : ℝ) = integerWord 1 := by
  norm_num [model, VeriTile.Triton.FP.MaskedSeqAuxBackward.model, arithmeticModel, withWitnessSigmoid, literalModel]

theorem one_word : (integerWord 1).f32 = fp32 1 := by
  decide +kernel

theorem scale (rest : Algebra Word) (p : Option ComputeDType) :
    (model rest).literal p .real (2.08 : ℝ) = store32 (fp32 (52 / 25)) := by
  norm_num [model, VeriTile.Triton.FP.MaskedSeqAuxBackward.model, arithmeticModel, withWitnessSigmoid,
    literalModel, fp32]

#axiomsClean one
#axiomsClean one_word
#axiomsClean scale

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.LiteralValues
