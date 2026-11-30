import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceAttentionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf initialLatent model witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (literalRest)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_dsink
open local_mla_fa4_hd256_absorb_sink_wgrad
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceAttentionSource

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

private abbrev body := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
abbrev arithmetic := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)
private abbrev keyCfg (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

private theorem key_model (rest : Algebra Word) :
    model (witnessRest (withKeyWidth (keyCfg rest))) = arithmetic rest := by
  change local_mla_fa4_absorb_sink_fwd.Model.backend (withBf16Sums rest) = _
  rw [← local_mla_fa4_absorb_sink_fwd.Model.sink_model]
  exact local_mla_fa4_absorb_sink_dsink.ReferenceOutput.normalization_backend (withKeyWidth rest)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem layout :
    slice 99 57 ++ (slice 156 49 ++ (slice 205 8 ++
      (slice 213 35 ++ (slice 248 35 ++ slice 283 24)))) = slice 99 208 := rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original in
/-- Reuse the audited attention stages from their actual prepared-state boundary. -/
theorem execute (rest : Algebra Word) (a : State Word)
    (ready : local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePreparation.Ready a) :
    ∃ t, Trace (arithmetic rest) limits (slice 99 208) a t ∧
      local_mla_fa4_hd256_absorb_sink_dsink.ReferenceScores.Scores t ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) ∧
      MemoryAs t "vto_copy_6" 1048576 (fun _ => bf plus16) := by
  let qSeed := relabel Query.names.symm a
  obtain ⟨q', qRun, qMem⟩ := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQuery.execute (cfg rest) qSeed
    (source_memory (names := Query.names) (source := "input0") (by decide +kernel) ready.prepared.tokens)
    (source_memory (names := Query.names) (source := "vto_copy") (by decide +kernel) ready.prepared.queryWeight)
    (source_memory (names := Query.names) (source := "vto_copy_1") (by decide +kernel) ready.prepared.queryGain)
    (source_memory (names := Query.names) (source := "vto_copy_2") (by decide +kernel) ready.prepared.queryHeads)
  let q := relabel Query.names q'
  have queryRun := Query.transport (arithmetic rest) a q' qRun
  have query : local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQuery.Query q :=
    target_memory (names := Query.names) (target := "vmm_1") (by decide +kernel) qMem
  have weights : local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey.KeyWeights q := by
    intro i live
    simpa only [local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey.KeyWeights, initialLatent, decide_eq_true_eq] using
      keep queryRun (by decide +kernel) ready.prepared.keyWeight i live
  let kSeed := relabel Key.names.symm q
  obtain ⟨k', kRun, latentMem, coefficientMem⟩ := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey.execute (keyCfg rest) kSeed
    (source_memory (names := Key.names) (source := "input0") (by decide +kernel)
      (keep queryRun (by decide +kernel) ready.prepared.tokens))
    (source_memory (names := Key.names) (source := "vto_copy_3") (by decide +kernel) weights)
    (source_memory (names := Key.names) (source := "vto_copy_4") (by decide +kernel)
      (keep queryRun (by decide +kernel) ready.prepared.keyGain))
  let k := relabel Key.names k'
  have keyRun := Key.transport (arithmetic rest) q k' (key_model rest ▸ kRun)
  have latent : local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKey.Latent k :=
    target_memory (names := Key.names) (target := "vmm_2") (by decide +kernel) latentMem
  have coefficients : MemoryAs k "vto_copy_22" 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent) :=
    target_memory (names := Key.names) (target := "vto_copy_22") (by decide +kernel) coefficientMem
  let hSeed := relabel KeyHeads.names.symm k
  obtain ⟨h', hRun, _, hMem⟩ := KeyOutput.executeWordsOriginal37 (projectionRest (witnessRest
    (literalRest (cfg rest)))) former hSeed
    (source_memory (names := KeyHeads.names) (source := "vto_copy_22") (by decide +kernel) coefficients)
    (source_memory (names := KeyHeads.names) (source := "vto_copy_5") (by decide +kernel)
      (keep (queryRun.concat keyRun) (by decide +kernel) ready.keys))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let h := relabel KeyHeads.names h'
  have headRun := KeyHeads.transport (arithmetic rest) k h' hRun
  have head : ReferenceScores.HeadKey h :=
    target_memory (names := KeyHeads.names) (target := "vmm_3") (by decide +kernel) hMem
  let qrSeed := relabel QueryRotation.names.symm h
  obtain ⟨qr', qrRun, qrMem⟩ := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceQueryRotary.execute (cfg rest) qrSeed
    (source_memory (names := QueryRotation.names) (source := "vmm_1") (by decide +kernel)
      (keep (keyRun.concat headRun) (by decide +kernel) query))
  let qr := relabel QueryRotation.names qr'
  have queryRotary := QueryRotation.transport (arithmetic rest) h qr' qrRun
  have ropeQuery : ReferenceScores.RopeQuery qr :=
    target_memory (names := QueryRotation.names) (target := "vcat") (by decide +kernel) qrMem
  let krSeed := relabel KeyRotation.names.symm qr
  obtain ⟨kr', krRun, krMem⟩ := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceKeyRotary.execute (keyCfg rest) krSeed
    (source_memory (names := KeyRotation.names) (source := "vmm_2") (by decide +kernel)
      (keep (headRun.concat queryRotary) (by decide +kernel) latent))
  let kr := relabel KeyRotation.names kr'
  have keyRotary := KeyRotation.transport (arithmetic rest) qr kr' (key_model rest ▸ krRun)
  have ropeKey : ReferenceScores.RopeKey kr :=
    target_memory (names := KeyRotation.names) (target := "vcat_1") (by decide +kernel) krMem
  have rotated := queryRotary.concat keyRotary
  let scoreSeed := relabel Scores.names.symm kr
  obtain ⟨t', tRun, tMem⟩ := ReferenceScores.execute (cfg rest) scoreSeed
    (source_memory (names := Scores.names) (source := "vmm_1") (by decide +kernel)
      (keep (keyRun.concat (headRun.concat rotated)) (by decide +kernel) query))
    (source_memory (names := Scores.names) (source := "vmm_3") (by decide +kernel)
      (keep rotated (by decide +kernel) head))
    (source_memory (names := Scores.names) (source := "vcat") (by decide +kernel)
      (keep keyRotary (by decide +kernel) ropeQuery))
    (source_memory (names := Scores.names) (source := "vcat_1") (by decide +kernel) ropeKey)
    (source_memory (names := Scores.names) (source := "vmasked_fill") (by decide +kernel)
      (keep (queryRun.concat (keyRun.concat (headRun.concat rotated))) (by decide +kernel) ready.mask))
  have scoreRun := Scores.transport (arithmetic rest) kr t' tRun
  have checked : Trace (arithmetic rest) limits (slice 99 208) a (relabel Scores.names t') :=
    layout ▸ queryRun.concat (keyRun.concat (headRun.concat (queryRotary.concat (keyRotary.concat scoreRun))))
  exact ⟨_, checked,
    target_memory (names := Scores.names) (target := "vadd_6") (by decide +kernel) tMem,
    keep checked (by decide +kernel) ready.sink,
    keep checked (by decide +kernel) ready.output⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAttention
