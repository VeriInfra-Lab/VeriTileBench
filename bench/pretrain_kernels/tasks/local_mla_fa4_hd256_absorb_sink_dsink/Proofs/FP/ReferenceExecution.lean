import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceParts
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceKeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceQueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf initialLatent model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
abbrev arithmetic (rest : Algebra Word) := backend (withKeyWidth rest)
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)
private abbrev keyCfg (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

private theorem key_model (rest : Algebra Word) :
    model (witnessRest (withKeyWidth (keyCfg rest))) = arithmetic rest := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums rest) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact normalization_backend (withKeyWidth rest)

theorem trace_key {code : List ComputeStmt} {s t : State Word} (rest : Algebra Word)
    (ran : Trace (model (witnessRest (withKeyWidth (keyCfg rest)))) limits code s t) :
    Trace (arithmetic rest) limits code s t :=
  key_model rest ▸ ran

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem query_layout : slice 80 19 ++ slice 99 57 = slice 80 76 := rfl

private theorem rotary_layout :
    slice 156 49 ++ (slice 205 8 ++ (slice 213 35 ++ slice 248 35)) = slice 156 127 := rfl

attribute [local irreducible] Kernels.original in
private theorem through_query (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits (body.take 156) s t ∧ ReferenceQuery.Query t ∧
      ReferenceKey.KeyWeights t ∧ ReferenceKey.KeyGain t ∧ ReferenceKey.TokenCells t ∧
      MemoryAs t "vto_copy_5" 1835008 (fun i =>
        bf (if i / 512 % 448 = 0 ∧ i % 512 = 0 then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else
          VeriTile.Triton.FP.PermutePair.plus16)) ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) ∧
      ReferenceScores.Mask t := by
  obtain ⟨a, ranA, packed⟩ := ReferencePrefix.execute (literalRest (cfg rest)) s input
  obtain ⟨b, ranB, saved, mask⟩ := ReferenceParts.sink (withKeyWidth rest) a
    (keep ranA (by decide +kernel) sink)
  obtain ⟨t, ranT, query⟩ := ReferenceQuery.execute (cfg rest) b
    (keep ranB (by decide +kernel) packed.tokens)
    (keep ranB (by decide +kernel) packed.queryWeight)
    (keep ranB (by decide +kernel) packed.queryGain)
    (keep ranB (by decide +kernel) packed.queryHeads)
  have checked : Trace (arithmetic rest) limits (slice 80 76) a t :=
    query_layout ▸ ranB.concat ranT
  have weights : ReferenceKey.KeyWeights a := by
    intro i live
    simpa only [ReferenceKey.KeyWeights, initialLatent, decide_eq_true_eq] using packed.keyWeight i live
  exact ⟨t, concatenate_prefix (body := body) ranA checked, query,
    keep checked (by decide +kernel) weights,
    keep checked (by decide +kernel) packed.keyGain,
    keep checked (by decide +kernel) packed.tokens,
    keep checked (by decide +kernel) packed.keyHeads,
    keep ranT (by decide +kernel) saved, keep ranT (by decide +kernel) mask⟩

attribute [local irreducible] Kernels.original in
private theorem through_rotary (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits (body.take 283) s t ∧
      ReferenceScores.HeadQuery t ∧ ReferenceScores.HeadKey t ∧
      ReferenceScores.RopeQuery t ∧ ReferenceScores.RopeKey t ∧ ReferenceScores.Mask t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := by
  obtain ⟨a, ranA, query, weights, gain, tokens, heads, saved, mask⟩ := through_query rest s input sink
  obtain ⟨b, keyNormRun, latent, coefficients⟩ := ReferenceKey.execute (keyCfg rest) a tokens weights gain
  have keyNorm := trace_key rest keyNormRun
  let machine := projectionRest (witnessRest (literalRest (cfg rest)))
  obtain ⟨c, headProject, _, headKey⟩ := KeyOutput.executeWordsOriginal37 machine limits b coefficients
    (keep keyNorm (by decide +kernel) heads) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have queryAtHeads := keep (keyNorm.concat headProject) (by decide +kernel) query
  obtain ⟨d, queryRotary, ropeQuery⟩ := ReferenceQueryRotary.execute (cfg rest) c queryAtHeads
  obtain ⟨t, keyRotaryRun, ropeKey⟩ := ReferenceKeyRotary.execute (keyCfg rest) d
    (keep (headProject.concat queryRotary) (by decide +kernel) latent)
  have keyRotary := trace_key rest keyRotaryRun
  have rotated := queryRotary.concat keyRotary
  have tail : Trace (arithmetic rest) limits (slice 156 127) a t :=
    rotary_layout ▸ keyNorm.concat (headProject.concat rotated)
  exact ⟨t, concatenate_prefix (body := body) ranA tail,
    keep rotated (by decide +kernel) queryAtHeads, keep rotated (by decide +kernel) headKey,
    keep keyRotary (by decide +kernel) ropeQuery, ropeKey,
    keep tail (by decide +kernel) mask, keep tail (by decide +kernel) saved⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : ReferencePrefix.Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, prepared, query, key, queryRope, keyRope, mask, saved⟩ := through_rotary rest s input sink
  obtain ⟨b, scored, words⟩ := ReferenceScores.execute (cfg rest) a query key queryRope keyRope mask
  obtain ⟨t, output, word⟩ := ReferenceParts.output (withKeyWidth rest) b words (keep scored (by decide +kernel) saved)
  exact ⟨t, concatenate_tail (body := body) (concatenate_prefix (body := body) prepared scored) output, word⟩

#axiomsClean key_model
#axiomsClean through_query
#axiomsClean through_rotary
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution
