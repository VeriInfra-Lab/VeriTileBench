import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateScoreGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateValueDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidateKeyDots
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.MaskLater
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScaleLater
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterValueLater
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.NarrowKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScatterKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.MaskEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.CandidatePointwise.ScaleEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.Arithmetic

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp one16 witnessRest)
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

abbrev program := Kernels.candidate.surfaceBody
abbrev limits := WitnessInput.bounds
abbrev slice (offset count : Nat) := (program.drop offset).take count
abbrev configured (rest : Algebra Word) := withBf16Add rest
abbrev arithmetic (rest : Algebra Word) := projectionRest (witnessRest (literalRest (configured rest)))
abbrev backend (rest : Algebra Word) := model (configured rest)

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {word : Nat → Cell Word} (ran : Trace M limits code s t)
    (frame : code.all (avoids r) = Bool.true) (seen : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i hi => (preserved M r i code frame s t ran.ran).trans (seen i hi)

private theorem initial_layout :
    slice 416 4 ++ (slice 420 24 ++ (slice 444 5 ++ (slice 449 5 ++ slice 454 4))) = slice 416 42 := rfl

private theorem later_layout :
    slice 416 42 ++ (slice 458 5 ++ (slice 463 5 ++ slice 468 5)) = slice 416 57 := rfl

private theorem earlier_layout :
    slice 473 4 ++ (slice 477 24 ++ (slice 501 5 ++ (slice 506 5 ++ slice 511 4))) = slice 473 42 := rfl

structure Later (s : State Word) : Prop where
  forward : CandidateProbabilities.Ready s
  values : MemoryAs s "candidate_vslice_backward_1" 524288 (fun _ => bf plus16)
  keys : MemoryAs s "candidate_vslice_backward_2" 524288 (fun _ => bf plus16)

attribute [local irreducible] Kernels.candidate in
theorem later (rest : Algebra Word) (s : State Word) (ready : CandidateProbabilities.Ready s) :
    ∃ t, Trace (backend rest) limits (slice 416 57) s t ∧ Later t := by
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
  obtain ⟨f, placeValue, placedValues⟩ := CandidatePointwise.ScatterValueLater.execute base e
    (keep sinceValue (by decide +kernel) valueWords)
  obtain ⟨g, keyCast, narrowKeys⟩ := CandidatePointwise.NarrowKeyLater.execute base f
    (keep placeValue (by decide +kernel) keyWords)
  obtain ⟨t, placeKey, placedKeys⟩ := CandidatePointwise.ScatterKeyLater.execute base g narrowKeys
  have ran := pin (throughKey.concat (placeValue.concat (keyCast.concat placeKey))) later_layout
  exact ⟨t, ran,
    ⟨⟨keep ran (by decide +kernel) ready.earlier,
       keep ran (by decide +kernel) ready.later,
       keep ran (by decide +kernel) ready.earlierWeights,
       keep ran (by decide +kernel) ready.laterWeights,
       keep ran (by decide +kernel) ready.values,
       keep ran (by decide +kernel) ready.upstream,
       keep ran (by decide +kernel) ready.firstQuery,
       keep ran (by decide +kernel) ready.secondQuery,
       keep ran (by decide +kernel) ready.normalizedKey⟩,
     keep (keyCast.concat placeKey) (by decide +kernel) placedValues, placedKeys⟩⟩

structure Both (s : State Word) : Prop where
  laterValues : MemoryAs s "candidate_vslice_backward_1" 524288 (fun _ => bf plus16)
  laterKeys : MemoryAs s "candidate_vslice_backward_2" 524288 (fun _ => bf plus16)
  earlierValues : MemoryAs s "candidate_vbmm_9" 262144 (fun _ => bf plus16)
  earlierKeys : MemoryAs s "candidate_vbmm_11" 262144 (fun _ => fp zero32)
  normalizedKey : MemoryAs s "candidate_vto_copy_22" 65536 (fun _ => bf one16)

attribute [local irreducible] Kernels.candidate in
theorem earlier (rest : Algebra Word) (s : State Word) (ready : Later s) :
    ∃ t, Trace (backend rest) limits (slice 473 42) s t ∧ Both t := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, valueDot, valueWords⟩ := CandidateValueDots.execute cfg .earlier s
    ready.forward.earlierWeights ready.forward.upstream
  have valueRun : Trace (backend rest) limits (slice 473 4) s a := valueDot
  obtain ⟨b, scoreGrad, probGrad⟩ := CandidateScoreGradient.earlier base a
    (keep valueRun (by decide +kernel) ready.forward.upstream)
    (keep valueRun (by decide +kernel) ready.forward.values)
    (keep valueRun (by decide +kernel) ready.forward.earlier)
  obtain ⟨c, masked, maskWords⟩ := CandidatePointwise.MaskEarlier.execute base b probGrad
  obtain ⟨d, scaled, scoreWords⟩ := CandidatePointwise.ScaleEarlier.execute base c maskWords
  have throughScale := valueRun.concat (scoreGrad.concat (masked.concat scaled))
  obtain ⟨t, keyDot, keyWords⟩ := CandidateKeyDots.execute cfg .earlier d
    (keep throughScale (by decide +kernel) ready.forward.firstQuery) scoreWords
  have keyRun : Trace (backend rest) limits (slice 511 4) d t := keyDot
  have sinceValue := scoreGrad.concat (masked.concat (scaled.concat keyRun))
  have ran := pin (valueRun.concat sinceValue) earlier_layout
  exact ⟨t, ran, ⟨keep ran (by decide +kernel) ready.values,
    keep ran (by decide +kernel) ready.keys, keep sinceValue (by decide +kernel) valueWords, keyWords,
    keep ran (by decide +kernel) ready.forward.normalizedKey⟩⟩

#axiomsClean later
#axiomsClean earlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.CandidateBackward
