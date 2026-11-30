import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.Candidate49MatrixStep
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateUnscaledScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateScoreSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateMaskSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.FirstMaskScores
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SecondMaskScores

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateScoreExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyWeight)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf model witnessRest scoreWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (newCausalHDWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_absorb_fwd.AbsorbedQuery (outputWord)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.candidate.surfaceBody
private abbrev stage (offset count : Nat) := (body.drop offset).take count
private abbrev arithmetic := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)
private abbrev keyCfg (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

private theorem same_model (rest : Algebra Word) :
    model (witnessRest (withKeyWidth (keyCfg rest))) = arithmetic rest := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums rest) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth rest)

private theorem transport_model {code : List ComputeStmt} {s t : State Word} (rest : Algebra Word)
    (ran : Trace (model (witnessRest (withKeyWidth (keyCfg rest)))) limits code s t) :
    Trace (arithmetic rest) limits code s t :=
  same_model rest ▸ ran

structure Inputs (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)
  absorbed : MemoryAs s "candidate_vbmm" 1048576 outputWord

private theorem first_layout : stage 270 37 ++ stage 307 22 = stage 270 59 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem first (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (stage 270 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateScoreSource.First.names
  let machine := model (witnessRest (withKeyWidth (keyCfg rest)))
  let seed := relabel names.symm s
  have queries : MemoryAs seed "candidate_vcat" 131072 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) input.query
  have keys : MemoryAs seed "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) input.key
  have latent : MemoryAs seed "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent) :=
    source_memory (names := names) (source := "candidate_vto_copy_19") (by decide +kernel) input.latent
  have absorbed : MemoryAs seed "candidate_vbmm" 1048576 outputWord :=
    source_memory (names := names) (source := "candidate_vbmm") (by decide +kernel) input.absorbed
  obtain ⟨a, unscaledRun, words⟩ :=
    CandidateUnscaledScores.First.execute (keyCfg rest) seed queries keys absorbed latent
  let b := relabel names a
  have unscaled := transport_model rest (CandidateScoreSource.First.transport machine s a unscaledRun)
  have observed : MemoryAs b "candidate_vadd_6" 131072 (fun _ => fp scoreWord) :=
    target_memory (names := names) (target := "candidate_vadd_6") (by decide +kernel) words
  let maskNames := CandidateMaskSource.First.names
  let maskSeed := relabel maskNames.symm b
  have scores : MemoryAs maskSeed "candidate_vbmm_2" 131072 (fun _ => fp scoreWord) :=
    source_memory (names := maskNames) (source := "candidate_vbmm_2") (by decide +kernel) observed
  obtain ⟨t, runMask, masked, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.FirstMask.execute (cfg rest) maskSeed scores
  have maskedRun := CandidateMaskSource.First.transport (arithmetic rest) b t runMask
  exact ⟨relabel maskNames t, pin (unscaled.concat maskedRun) first_layout,
    target_memory (names := maskNames) (target := "candidate_vmasked_fill_2") (by decide +kernel) masked⟩

#axiomsClean first

private theorem second_layout : stage 374 37 ++ stage 411 22 = stage 374 59 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem second (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (stage 374 59) s t ∧
      MemoryAs t "candidate_vmasked_fill_3" 131072 (fun i => fp (newCausalHDWord i)) := by
  let names := CandidateScoreSource.Second.names
  let machine := model (witnessRest (withKeyWidth (keyCfg rest)))
  let seed := relabel names.symm s
  have queries : MemoryAs seed "candidate_vcat" 131072 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat") (by decide +kernel) input.query
  have keys : MemoryAs seed "candidate_vcat_1" 16384 (fun _ => bf plus16) :=
    source_memory (names := names) (source := "candidate_vcat_1") (by decide +kernel) input.key
  have latent : MemoryAs seed "candidate_vto_copy_19" 131072 (fun _ => bf keyLatent) :=
    source_memory (names := names) (source := "candidate_vto_copy_19") (by decide +kernel) input.latent
  have absorbed : MemoryAs seed "candidate_vbmm" 1048576 outputWord :=
    source_memory (names := names) (source := "candidate_vbmm") (by decide +kernel) input.absorbed
  obtain ⟨a, unscaledRun, words⟩ :=
    CandidateUnscaledScores.Second.execute (keyCfg rest) seed queries keys absorbed latent
  let b := relabel names a
  have unscaled := transport_model rest (CandidateScoreSource.Second.transport machine s a unscaledRun)
  have observed : MemoryAs b "candidate_vadd_8" 131072 (fun _ => fp scoreWord) :=
    target_memory (names := names) (target := "candidate_vadd_8") (by decide +kernel) words
  let maskNames := CandidateMaskSource.Second.names
  let maskSeed := relabel maskNames.symm b
  have scores : MemoryAs maskSeed "candidate_vbmm_4" 131072 (fun _ => fp scoreWord) :=
    source_memory (names := maskNames) (source := "candidate_vbmm_4") (by decide +kernel) observed
  obtain ⟨t, runMask, masked, _⟩ := local_mla_fa4_hd256_nonabsorb_sink_fwd.CandidateScores.SecondMask.execute (cfg rest) maskSeed scores
  have maskedRun := CandidateMaskSource.Second.transport (arithmetic rest) b t runMask
  exact ⟨relabel maskNames t, pin (unscaled.concat maskedRun) second_layout,
    target_memory (names := maskNames) (target := "candidate_vmasked_fill_3") (by decide +kernel) masked⟩

#axiomsClean second

structure Ready (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  absorbed : MemoryAs s "candidate_vbmm" 1048576 outputWord
  latent : MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)
  keyHeads : MemoryAs s "candidate_vto_copy_5" 1835008 (fun i =>
    bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then keyWeight else plus16))
  outputWeights : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  sink : local_mla_fa4_hd256_absorb_sink_dsink.CandidateAttentionInput.SavedSink s

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (words : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (words i live)

private theorem prefix_layout : stage 266 4 ++ stage 270 59 = stage 266 63 := rfl

attribute [local irreducible] Kernels.candidate in
theorem initial (rest : Algebra Word) (s : State Word) (input : local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity))
    (gradient : MemoryAs s "input1" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend rest) limits (body.take 329) s t ∧ Ready t ∧
      MemoryAs t "candidate_vmasked_fill_2" 131072 (fun i => fp (newCausalHDWord i)) := by
  let config := withLog rest
  let primitive := projectionRest (witnessRest (literalRest (cfg config)))
  obtain ⟨a, initialRun, initialReady⟩ := CandidateAttentionInput.execute config s input sink gradient
  obtain ⟨b, absorbedRun, q, _⟩ := local_mla_fa4_hd256_absorb_reuse_sink_dsink.AbsorbedQuery.execute primitive limits a
    initialReady.query initialReady.keyHeads (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have rotatedQ := keep absorbedRun (by decide +kernel) initialReady.queryRotary
  have rotatedK := keep absorbedRun (by decide +kernel) initialReady.keyRotary
  have latent := keep absorbedRun (by decide +kernel) initialReady.key
  obtain ⟨t, scoreRun, scores⟩ := first config b ⟨rotatedQ, rotatedK, latent, q⟩
  have done : Trace (local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend rest) limits (stage 266 63) a t :=
    pin (absorbedRun.concat scoreRun) prefix_layout
  exact ⟨t, concatenate_prefix (body := body) initialRun done,
    ⟨keep scoreRun (by decide +kernel) rotatedQ, keep scoreRun (by decide +kernel) rotatedK,
      keep scoreRun (by decide +kernel) q, keep scoreRun (by decide +kernel) latent,
      keep done (by decide +kernel) initialReady.keyHeads,
      keep done (by decide +kernel) initialReady.outputWeight, keep done (by decide +kernel) initialReady.sink⟩,
    scores⟩

#axiomsClean initial

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateScoreExecution
