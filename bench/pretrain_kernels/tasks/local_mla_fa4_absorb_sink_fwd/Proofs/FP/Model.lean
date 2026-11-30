import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.NormalizationWords
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd

noncomputable section

abbrev before_key_width (rest : Algebra Word) :=
  projectionRest (SinkPreparation.literalRest rest)

abbrev primitive (rest : Algebra Word) := witnessRest (withKeyWidth (before_key_width rest))

abbrev backend (rest : Algebra Word) := model (primitive rest)

private theorem distinct_literals (rest : Algebra Word) :
    withKeyWidth (before_key_width rest) =
      projectionRest (SinkPreparation.literalRest (withKeyWidth rest)) := by
  unfold before_key_width withKeyWidth projectionRest SinkPreparation.literalRest
  congr
  funext precision dtype value
  by_cases keyWidth : value = 512.0
  · subst value
    norm_num
  · simp [keyWidth]

theorem sink_model (rest : Algebra Word) :
    SinkPreparation.model (withKeyWidth rest) = backend rest := by
  rw [SinkSource.base_model, ← distinct_literals rest]

#axiomsClean sink_model

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model
