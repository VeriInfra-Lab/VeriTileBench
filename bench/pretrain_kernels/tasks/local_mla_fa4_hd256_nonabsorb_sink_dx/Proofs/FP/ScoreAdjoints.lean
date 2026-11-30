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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ScoreAdjoints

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


open VeriTile.Triton.FP.NonAbsorbWideScore (headLane32)
open local_mla_fa4_absorb_sink_dsink.CandidateNormalization (probabilityCell)
open CandidateProbabilityCasts (Weights)

theorem later (rest : Algebra Word) (s : State Word)
    (weights : Weights s "candidate_vto_copy_30")
    (prob : MemoryAs s "candidate_vsoftmax_1" 132096 probabilityCell)
    (values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16))
    (upstream : MemoryAs s "candidate_vmm_4" 524288 (fun _ => bf plus16))
    (query : MemoryAs s "candidate_vto_copy_27" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice 416 42) s t ∧
      MemoryAs t "candidate_vbmm_6" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vbmm_8" 262144 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vmul_22" 131072 (fun _ => fp zero32) := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, valueDot, valueWords⟩ := CandidateValueDots.execute cfg .later s
    weights upstream
  have valueRun : Trace (backend rest) limits (slice 416 4) s a := valueDot
  obtain ⟨b, scoreGrad, probGrad⟩ := CandidateScoreGradient.later base a
    (keep valueRun (by decide +kernel) upstream)
    (keep valueRun (by decide +kernel) values)
    (keep valueRun (by decide +kernel) prob)
  obtain ⟨c, masked, maskWords⟩ := CandidatePointwise.MaskLater.execute base b probGrad
  obtain ⟨d, scaled, scoreWords⟩ := CandidatePointwise.ScaleLater.execute base c maskWords
  have throughScale := valueRun.concat (scoreGrad.concat (masked.concat scaled))
  obtain ⟨e, keyDot, keyWords⟩ := CandidateKeyDots.execute cfg .later d
    (keep throughScale (by decide +kernel) query) scoreWords
  have keyRun : Trace (backend rest) limits (slice 454 4) d e := keyDot
  have throughKey := pin (valueRun.concat (scoreGrad.concat (masked.concat (scaled.concat keyRun)))) initial_layout
  exact ⟨e, throughKey, keep (scoreGrad.concat (masked.concat (scaled.concat keyRun))) (by decide +kernel) valueWords,
    keyWords, keep keyRun (by decide +kernel) scoreWords⟩

theorem earlier (rest : Algebra Word) (s : State Word)
    (weights : Weights s "candidate_vto_copy_26")
    (prob : MemoryAs s "candidate_vsoftmax" 132096 probabilityCell)
    (values : MemoryAs s "candidate_vbmm_1" 524288 (fun _ => bf plus16))
    (upstream : MemoryAs s "candidate_vmm_4" 524288 (fun _ => bf plus16))
    (query : MemoryAs s "candidate_vto_copy_23" 262144 (fun i => fp (headLane32 Bool.true (decide (i % 256 = 0))))) :
    ∃ t, Trace (backend rest) limits (slice 473 42) s t ∧
      MemoryAs t "candidate_vbmm_9" 262144 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vbmm_11" 262144 (fun _ => fp zero32) ∧
      MemoryAs t "candidate_vmul_23" 131072 (fun _ => fp zero32) := by
  let base := configured rest
  let cfg := arithmetic rest
  obtain ⟨a, valueDot, valueWords⟩ := CandidateValueDots.execute cfg .earlier s
    weights upstream
  have valueRun : Trace (backend rest) limits (slice 473 4) s a := valueDot
  obtain ⟨b, scoreGrad, probGrad⟩ := CandidateScoreGradient.earlier base a
    (keep valueRun (by decide +kernel) upstream)
    (keep valueRun (by decide +kernel) values)
    (keep valueRun (by decide +kernel) prob)
  obtain ⟨c, masked, maskWords⟩ := CandidatePointwise.MaskEarlier.execute base b probGrad
  obtain ⟨d, scaled, scoreWords⟩ := CandidatePointwise.ScaleEarlier.execute base c maskWords
  have throughScale := valueRun.concat (scoreGrad.concat (masked.concat scaled))
  obtain ⟨t, keyDot, keyWords⟩ := CandidateKeyDots.execute cfg .earlier d
    (keep throughScale (by decide +kernel) query) scoreWords
  have keyRun : Trace (backend rest) limits (slice 511 4) d t := keyDot
  have throughKey := pin (valueRun.concat (scoreGrad.concat (masked.concat (scaled.concat keyRun)))) earlier_layout
  exact ⟨t, throughKey, keep (scoreGrad.concat (masked.concat (scaled.concat keyRun))) (by decide +kernel) valueWords,
    keyWords, keep keyRun (by decide +kernel) scoreWords⟩

#axiomsClean later
#axiomsClean earlier
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ScoreAdjoints
