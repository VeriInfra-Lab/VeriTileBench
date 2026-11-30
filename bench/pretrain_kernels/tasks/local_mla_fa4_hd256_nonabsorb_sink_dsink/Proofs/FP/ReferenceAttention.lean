import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.OriginalScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf one16 sixteen32 oldCausalWord initialLatent headLane witnessRest)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Triton.FP.HD256NonAbsorbScore.SinkScores
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_nonabsorb_sink_fwd
open HeadConcatenationExecution
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 24000000

private abbrev former := ProjectionPrefix.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev block (i n : Nat) := (donor.drop i).take n
private abbrev names := ReferenceSource.names
private abbrev Model := SinkPreparation.model

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M former code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private abbrev Query (s : State Word) :=
  MemoryAs s "vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
private abbrev Latent (s : State Word) :=
  MemoryAs s "vmm_2" 81920 (fun i => bf (initialLatent (decide (i % 320 < 256))))
private abbrev Key (s : State Word) :=
  MemoryAs s "vmm_3" 917504 (fun i => bf (headLane Bool.false (decide (i % 448 = 0))))
private abbrev Mask (s : State Word) :=
  MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
private abbrev Scores (s : State Word) :=
  MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)

private theorem query_layout :
    block 99 8 ++ (block 107 36 ++ (block 143 5 ++ block 148 8)) = block 99 57 := rfl

attribute [local irreducible] QueryNormalization.Narrow.run in
private theorem query (rest : Algebra Word) (s : State Word) (p : ReferencePrefix.Prepared s) :
    ∃ t, Trace (Model rest) former (block 99 57) s t ∧ Query t := by
  let cfg := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest cfg
  have weights : MemoryAs s "vto_copy" 131072
      (fun i => bf (initialLatent (decide (i % 512 = 0)))) := by
    intro i live
    simpa only [initialLatent, decide_eq_true_eq] using p.queryWeights i live
  obtain ⟨a, dot, _, product⟩ := QueryDot.execute QueryDot.originalLayout primitive former s p.values weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have queryDot : Trace (Model rest) former (block 99 8) s a :=
    pin dot QueryDot.original_source
  obtain ⟨b, normalized, words, _⟩ := NormalizedQuery.original_normalizes rest a product
    (keep queryDot (by decide +kernel) p.queryNorm)
  let narrowLayout := QueryNormalization.Narrow.originalLayout
  let c := QueryNormalization.Narrow.run narrowLayout primitive 65536 b
  have narrowed : Trace (Model rest) former (block 143 5) b c.val :=
    pin ⟨c.property, QueryNormalization.Narrow.safe narrowLayout primitive 65536 b former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ QueryNormalization.Narrow.original_source
  have normalizedWords := QueryNormalization.Narrow.words narrowLayout primitive 65536 b (by decide) words
  obtain ⟨t, head, _, result⟩ := HeadDot.execute HeadDot.originalLayout cfg former c.val normalizedWords
    (keep narrowed (by decide +kernel)
      (keep normalized (by decide +kernel) (keep queryDot (by decide +kernel) p.queryHeads)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ran : Trace (Model rest) former (block 148 8) c.val t := pin head HeadDot.original_source
  exact ⟨t, pin (queryDot.concat (normalized.concat (narrowed.concat ran))) query_layout, result⟩

private theorem key_layout :
    block 156 8 ++ (block 164 5 ++ (block 169 36 ++ block 205 8)) = block 156 57 := rfl

attribute [local irreducible] KeyWiden.run in
private theorem key (rest : Algebra Word) (s : State Word) (p : ReferencePrefix.Prepared s) :
    ∃ t, Trace (Model rest) former (block 156 57) s t ∧ Latent t ∧ Key t := by
  let cfg := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest cfg
  have weights : MemoryAs s "vto_copy_3" 163840
      (fun i => bf (initialLatent (decide (i / 512 < 256 ∧ i % 512 = 0)))) := by
    intro i live
    simpa only [initialLatent, decide_eq_true_eq] using p.keyWeights i live
  obtain ⟨a, dot, _, latent⟩ := KeyDot.execute KeyDot.originalLayout primitive former s p.values weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyDot : Trace (Model rest) former (block 156 8) s a := pin dot KeyDot.original_source
  let wideLayout := KeyWiden.originalLayout
  let b := KeyWiden.run wideLayout primitive 65536 a
  have widened : Trace (Model rest) former (block 164 5) a b.val :=
    pin ⟨b.property, KeyWiden.safe wideLayout primitive 65536 a former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ KeyWiden.original_source
  have wideWords := KeyWiden.words wideLayout primitive 65536 a (by decide) latent
  have throughWiden := keyDot.concat widened
  obtain ⟨c, normalization, norm, _⟩ := KeyNormalization.execute KeyNormalization.originalLayout primitive former
    (by decide +kernel) b.val wideWords (keep throughWiden (by decide +kernel) p.keyNorm)
  have normalized : Trace (Model rest) former (block 169 36) b.val c := pin normalization KeyNormalization.original_source.symm
  obtain ⟨t, heads, _, words⟩ := OriginalKeyHeads.executeWordsOriginal37 cfg former c norm
    (keep normalized (by decide +kernel) (keep throughWiden (by decide +kernel) p.keyHeads))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have restRun := widened.concat (normalized.concat heads)
  exact ⟨t, pin (keyDot.concat restRun) key_layout, keep restRun (by decide +kernel) latent, words⟩

private theorem heads_layout :
    block 213 70 ++ (block 283 5 ++ block 288 5) = block 213 80 := rfl

private theorem heads (rest : Algebra Word) (s : State Word) (q : Query s) (l : Latent s) (k : Key s) :
    ∃ t, Trace (Model rest) former (block 213 80) s t ∧
      MemoryAs t "vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))) ∧
      MemoryAs t "vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))) := by
  obtain ⟨a, rotary, ropeQ, ropeK, _⟩ := RotaryExecution.execute RotaryExecution.originalLayout rest s
    RotaryExecution.original_fits q l
  have ranA : Trace (Model rest) former (block 213 70) s a := pin rotary RotaryExecution.original_source.symm
  obtain ⟨b, queryConcat, qWords, _⟩ := OriginalQuery.execute rest a (keep ranA (by decide +kernel) q) ropeQ
  obtain ⟨t, keyConcat, kWords, _⟩ := OriginalKey.execute rest b
    (keep queryConcat (by decide +kernel) (keep ranA (by decide +kernel) k))
    (keep queryConcat (by decide +kernel) ropeK)
  exact ⟨t, pin (ranA.concat (queryConcat.concat keyConcat)) heads_layout,
    keep keyConcat (by decide +kernel) qWords, kWords⟩

private theorem score_layout :
    block 293 4 ++ (block 297 5 ++ block 302 5) = block 293 14 := rfl

attribute [local irreducible] runOriginal55 runOriginal56 in
private theorem scores (rest : Algebra Word) (s : State Word) (mask : Mask s)
    (q : MemoryAs s "vcat_2" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0)))))
    (k : MemoryAs s "vcat_3" 524288 (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))) :
    ∃ t, Trace (Model rest) former (block 293 14) s t ∧ Scores t := by
  let cfg := witnessRest (SinkPreparation.literalRest rest)
  let primitive := projectionRest cfg
  obtain ⟨a, dot, _, score⟩ := runScoreOriginal54 cfg former s q k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let b := runOriginal55 cfg 262144 a
  have scaled : Trace (Model rest) former (block 297 5) a b.val :=
    pin ⟨b.property, safeOriginal55 cfg 262144 a former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ widthOriginal55_exact
  have scaledWords := stageWordsOriginal55 cfg 262144 a (by decide) score
  let t := runOriginal56 primitive 262144 b.val
  have added : Trace (Model rest) former (block 302 5) b.val t.val :=
    pin ⟨t.property, safeOriginal56 primitive 262144 b.val former
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩ widthOriginal56_exact
  have reads := keep (dot.concat scaled) (by decide +kernel) mask
  exact ⟨t.val, pin (dot.concat (scaled.concat added)) score_layout,
    stageWordsOriginal56 primitive 262144 b.val (by decide) scaledWords reads⟩

private theorem binding :
    block 99 57 ++ (block 156 57 ++ (block 213 80 ++ block 293 14)) = block 99 208 := rfl

private theorem donorPrepared {s : State Word} (p : ReferencePrefix.Prepared s) :
    ReferencePrefix.Prepared (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) p.values,
   source_memory (names := names) (by decide +kernel) p.queryWeights,
   source_memory (names := names) (by decide +kernel) p.queryNorm,
   source_memory (names := names) (by decide +kernel) p.queryHeads,
   source_memory (names := names) (by decide +kernel) p.keyWeights,
   source_memory (names := names) (by decide +kernel) p.keyNorm,
   source_memory (names := names) (by decide +kernel) p.keyHeads,
   source_memory (names := names) (by decide +kernel) p.outputWeights⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (p : ReferencePrefix.Prepared s)
    (sink : MemoryAs s "vto_copy_18" 8 (fun _ => bf negativeInf16)) (mask : Mask s) :
    ∃ t, Trace (backend rest) limits ((target.drop 99).take 208) s t ∧ Scores t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf negativeInf16) := by
  let seed := relabel names.symm s
  let cfg := withBf16Sums rest
  have inputs := donorPrepared p
  obtain ⟨a, ranQ, wordsQ⟩ := query cfg seed inputs
  have intact : ReferencePrefix.Prepared a := by
    exact ⟨keep ranQ (by decide +kernel) inputs.values, keep ranQ (by decide +kernel) inputs.queryWeights,
      keep ranQ (by decide +kernel) inputs.queryNorm, keep ranQ (by decide +kernel) inputs.queryHeads,
      keep ranQ (by decide +kernel) inputs.keyWeights, keep ranQ (by decide +kernel) inputs.keyNorm,
      keep ranQ (by decide +kernel) inputs.keyHeads, keep ranQ (by decide +kernel) inputs.outputWeights⟩
  obtain ⟨b, ranK, latent, values⟩ := key cfg a intact
  obtain ⟨c, ranH, qHeads, kHeads⟩ := heads cfg b (keep ranK (by decide +kernel) wordsQ) latent values
  have maskAtSeed : Mask seed := source_memory (names := names) (by decide +kernel) mask
  have maskAtHeads := keep ranH (by decide +kernel)
    (keep ranK (by decide +kernel) (keep ranQ (by decide +kernel) maskAtSeed))
  obtain ⟨t, ranS, result⟩ := scores cfg c maskAtHeads qHeads kHeads
  have ran := pin (ranQ.concat (ranK.concat (ranH.concat ranS))) binding
  have physical := ReferenceSource.middle (backend rest) s t (normalization_backend rest ▸ ran)
  have saved : MemoryAs (relabel names t) "vto_copy_18" 8 (fun _ => bf negativeInf16) := fun i live =>
    (preserved _ "vto_copy_18" i _ (by decide +kernel) s _ physical.ran).trans (sink i live)
  exact ⟨relabel names t, physical, target_memory (names := names) (by decide +kernel) result, saved⟩

#axiomsClean query
#axiomsClean key
#axiomsClean heads
#axiomsClean scores
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceAttention
