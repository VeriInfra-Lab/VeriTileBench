import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateBackward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateScoreGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidateKeyDots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.MaskLater
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScaleLater
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterValueLater
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.NarrowKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.MaskEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScaleEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateGradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 witnessRest headLane32)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model literalRest)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 11500000

open local_mla_fa4_nonabsorb_sink_wgrad
open local_mla_fa4_nonabsorb_sink_wgrad.CandidateBackward (arithmetic backend configured keep limits slice)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)

private theorem initial_layout :
    slice 416 4 ++ (slice 420 24 ++ (slice 444 5 ++ (slice 449 5 ++ slice 454 4))) = slice 416 42 := rfl

private theorem earlier_layout :
    slice 473 4 ++ (slice 477 24 ++ (slice 501 5 ++ (slice 506 5 ++ slice 511 4))) = slice 473 42 := rfl


open local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback (Zero16 Zero32)

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_wgrad.Kernels.candidate in
theorem later (rest : Algebra Word) (s : State Word) (ready : CandidateProbabilities.Ready s) :
    ∃ t, Trace (backend rest) limits (slice 416 42) s t ∧
      Zero16 t "candidate_vbmm_6" 131072 ∧ Zero32 t "candidate_vbmm_8" 196608 ∧
      Zero32 t "candidate_vmul_22" 131072 := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, valueDot, valueWords⟩ := CandidateValueDots.execute cfg .later s
    ready.laterWeights ready.upstream
  have valueRun : Trace (backend rest) limits (slice 416 4) s a := valueDot
  obtain ⟨b, scoreGrad, probGrad⟩ := CandidateScoreGradient.later base a
    (keep valueRun (by decide +kernel) ready.upstream)
    (keep valueRun (by decide +kernel) ready.values)
    (keep valueRun (by decide +kernel) ready.later)
  obtain ⟨c, masked, maskWords⟩ := CandidatePointwise.MaskLater.execute base b probGrad
  obtain ⟨d, scaled, scoreWords⟩ := CandidatePointwise.ScaleLater.execute base c maskWords
  have throughScale := valueRun.concat (scoreGrad.concat (masked.concat scaled))
  obtain ⟨e, keyDot, keyWords⟩ := CandidateKeyDots.execute cfg .later d
    (keep throughScale (by decide +kernel) ready.secondQuery) scoreWords
  have keyRun : Trace (backend rest) limits (slice 454 4) d e := keyDot
  have throughKey := pin (valueRun.concat (scoreGrad.concat (masked.concat (scaled.concat keyRun)))) initial_layout
  have sinceValue := scoreGrad.concat (masked.concat (scaled.concat keyRun))
  exact ⟨e, throughKey, keep sinceValue (by decide +kernel) valueWords,
    keyWords, keep keyRun (by decide +kernel) scoreWords⟩

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_wgrad.Kernels.candidate in
theorem place (rest : Algebra Word) (s : State Word)
    (value : Zero16 s "candidate_vbmm_6" 131072) (key : Zero32 s "candidate_vbmm_8" 196608) :
    ∃ t, Trace (backend rest) limits (slice 458 15) s t ∧ Zero16 t "candidate_vslice_backward_1" 262144 ∧
      Zero16 t "candidate_vslice_backward_2" 393216 := by
  let base := configured rest
  obtain ⟨f, placeValue, placedValues⟩ := CandidatePointwise.ScatterValueLater.execute base s value
  obtain ⟨g, keyCast, narrowKeys⟩ := CandidatePointwise.NarrowKeyLater.execute base f
    (keep placeValue (by decide +kernel) key)
  obtain ⟨t, placeKey, placedKeys⟩ := CandidatePointwise.ScatterKeyLater.execute base g narrowKeys
  have first := next 458 5 5 placeValue keyCast
  exact ⟨t, next 458 10 5 first placeKey,
    keep (keyCast.concat placeKey) (by decide +kernel) placedValues, placedKeys⟩

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_wgrad.Kernels.candidate in
theorem earlier (rest : Algebra Word) (s : State Word)
    (weights : CandidateProbabilityCasts.Weights s "candidate_vto_copy_26")
    (probability : MemoryAs s "candidate_vsoftmax" 132096
      local_mla_fa4_absorb_sink_dsink.CandidateNormalization.probabilityCell)
    (values : Zero16 s "candidate_vbmm_1" 262144) (upstream : Zero16 s "candidate_vmm_4" 262144)
    (query : MemoryAs s "candidate_vto_copy_23" 196608
      (fun i => fp (headLane32 Bool.true (decide (i % 192 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice 473 42) s t ∧
      Zero16 t "candidate_vbmm_9" 131072 ∧ Zero32 t "candidate_vbmm_11" 196608 ∧
      Zero32 t "candidate_vmul_23" 131072 := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, valueDot, valueWords⟩ := CandidateValueDots.execute cfg .earlier s
    weights upstream
  have valueRun : Trace (backend rest) limits (slice 473 4) s a := valueDot
  obtain ⟨b, scoreGrad, probGrad⟩ := CandidateScoreGradient.earlier base a
    (keep valueRun (by decide +kernel) upstream)
    (keep valueRun (by decide +kernel) values)
    (keep valueRun (by decide +kernel) probability)
  obtain ⟨c, masked, maskWords⟩ := CandidatePointwise.MaskEarlier.execute base b probGrad
  obtain ⟨d, scaled, scoreWords⟩ := CandidatePointwise.ScaleEarlier.execute base c maskWords
  have throughScale := valueRun.concat (scoreGrad.concat (masked.concat scaled))
  obtain ⟨t, keyDot, keyWords⟩ := CandidateKeyDots.execute cfg .earlier d
    (keep throughScale (by decide +kernel) query) scoreWords
  have keyRun : Trace (backend rest) limits (slice 511 4) d t := keyDot
  have sinceValue := scoreGrad.concat (masked.concat (scaled.concat keyRun))
  have ran := pin (valueRun.concat sinceValue) earlier_layout
  exact ⟨t, ran, keep sinceValue (by decide +kernel) valueWords, keyWords,
    keep keyRun (by decide +kernel) scoreWords⟩

#axiomsClean later
#axiomsClean place
#axiomsClean earlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.CandidateGradient
