import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest projectionModel)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (withSincos backend primitive)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile with_origin)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 3600000

abbrev startInput (rest : Algebra Word) := profile (withSincos rest)
abbrev geometricInput (rest : Algebra Word) := projectionRest (literalRest rest)

theorem agree (rest : Algebra Word) :
    local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.model (startInput rest) =
      backend (geometricInput rest) := by
  apply congrArg model
  cases rest
  simp only [projectionRest, witnessRest, literalRest, profile, with_origin, withSincos,
    startInput, geometricInput]
  congr 1
  funext p d x
  by_cases scaled : x = 0.02209708691207961
  · subst x
    norm_num
  · by_cases half : x = 0.5
    · subst x
      norm_num
    · simp [scaled, half]

#axiomsClean agree

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.GeometryBackend
