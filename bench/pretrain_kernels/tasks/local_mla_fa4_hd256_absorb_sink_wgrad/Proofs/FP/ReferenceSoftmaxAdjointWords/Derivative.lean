import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.NaNGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjointWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (evaluate)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem derivative_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows)
    (probability : s.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32)) :
    (evaluate rest rows .differentiate s).val.mem "vsoftmax_backward_data" 0 =
      fp (FP.Value.qNaN .fp32) := by
  simp only [evaluate]
  rw [dense_at rows "vsoftmax_backward_data" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : 0 / 132096 % 2 * 132096 + 0 / 16512 % 8 * 16512 +
        0 / 129 % 128 * 129 + 0 % 129 = 0 := by decide
  rw [address, probability, read_fp]
  exact congrArg fp (NaNGradient.nan_probability _ _)

#axiomsClean derivative_word

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjointWords
