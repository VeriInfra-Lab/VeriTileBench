import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotaryDonor

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent sixteen16 one16 queryWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_dsink
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource (names)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 4800000

private abbrev body := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev cfg (rest : Algebra Word) := withBf16Sums (withKeyWidth rest)
private abbrev keyCfg (rest : Algebra Word) :=
  local_mla_fa4_absorb_sink_fwd.Model.before_key_width (withBf16Sums rest)

private abbrev query (s : State Word) :=
  MemoryAs s "candidate_vmm_1" 524288 (fun i => bf (headLane Bool.true (decide (i % 256 = 0))))
private abbrev latent (s : State Word) :=
  MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))
private abbrev coefficients (s : State Word) := MemoryAs s "candidate_vto_copy_22" 131072 (fun _ => bf keyLatent)

structure Inputs (s : State Word) : Prop where
  tokens : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeight : MemoryAs s "candidate_vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "candidate_vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeight : MemoryAs s "candidate_vto_copy_3" 294912
    (fun i => bf (if i / 512 < 512 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyGain : MemoryAs s "candidate_vto_copy_4" 512 (fun _ => bf keyLatent)

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem normalize_layout : slice 90 57 ++ slice 147 49 = slice 90 106 := rfl

private theorem rotary_layout : slice 196 35 ++ slice 231 35 = slice 196 70 := rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem normalize (rest : Algebra Word) (s : State Word) (p : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (slice 90 106) s t ∧ query t ∧ latent t ∧ coefficients t := by
  let seed := relabel names.symm s
  obtain ⟨oldQ, oldQuery, qMem⟩ := CandidateQuery.execute (cfg rest) seed
    (source_memory (names := names) (source := "input0") (by decide +kernel) p.tokens)
    (source_memory (names := names) (source := "candidate_vto_copy") (by decide +kernel) p.queryWeight)
    (source_memory (names := names) (source := "candidate_vto_copy_1") (by decide +kernel) p.queryGain)
    (source_memory (names := names) (source := "candidate_vto_copy_2") (by decide +kernel) p.queryHeads)
  let q := relabel names oldQ
  have queryRun := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.query (arithmetic rest) s oldQ oldQuery
  have qWord : query q :=
    target_memory (names := names) (target := "candidate_vmm_1") (by decide +kernel) qMem
  have wg : MemoryAs q "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    intro i live
    simpa only [initialLatent, decide_eq_true_eq] using keep queryRun (by decide +kernel) p.keyWeight i live
  let kSeed := relabel names.symm q
  obtain ⟨oldK, oldKey, latentMem, keyMem⟩ := CandidateKey.execute (keyCfg rest) kSeed
    (source_memory (names := names) (source := "input0") (by decide +kernel) (keep queryRun (by decide +kernel) p.tokens))
    (source_memory (names := names) (source := "candidate_vto_copy_3") (by decide +kernel) wg)
    (source_memory (names := names) (source := "candidate_vto_copy_4") (by decide +kernel) (keep queryRun (by decide +kernel) p.keyGain))
  have keyRun := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.key (arithmetic rest) q oldK
    (local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.trace_key rest oldKey)
  exact ⟨relabel names oldK, normalize_layout ▸ queryRun.concat keyRun, keep keyRun (by decide +kernel) qWord,
    target_memory (names := names) (target := "candidate_vmm_2") (by decide +kernel) latentMem,
    target_memory (names := names) (target := "candidate_vto_copy_22") (by decide +kernel) keyMem⟩

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
private theorem rotate (rest : Algebra Word) (s : State Word) (qs : query s) (ks : latent s) :
    ∃ t, Trace (arithmetic rest) limits (slice 196 70) s t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨a, oldQuery, qMem⟩ := CandidateQueryRotary.execute (cfg rest) seed
    (source_memory (names := names) (source := "candidate_vmm_1") (by decide +kernel) qs)
  let q := relabel names a
  have queryRun := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.queryRotation (arithmetic rest) s a oldQuery
  let kSeed := relabel names.symm q
  obtain ⟨b, oldKey, kMem⟩ := CandidateKeyRotary.execute (keyCfg rest) kSeed
    (source_memory (names := names) (source := "candidate_vmm_2") (by decide +kernel)
      (keep queryRun (by decide +kernel) ks))
  have keyRun := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.keyRotation (arithmetic rest) q b
    (local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.trace_key rest oldKey)
  exact ⟨relabel names b, rotary_layout ▸ queryRun.concat keyRun,
    keep keyRun (by decide +kernel)
      (target_memory (names := names) (target := "candidate_vcat") (by decide +kernel) qMem),
    target_memory (names := names) (target := "candidate_vcat_1") (by decide +kernel) kMem⟩

private theorem prepared_layout : slice 90 106 ++ slice 196 70 = slice 90 176 := rfl

attribute [local irreducible] local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (p : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (slice 90 176) s t ∧ query t ∧ latent t ∧ coefficients t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  obtain ⟨b, normalized, q, k, weights⟩ := normalize rest s p
  obtain ⟨t, rotated, qr, kr⟩ := rotate rest b q k
  exact ⟨t, prepared_layout ▸ normalized.concat rotated,
    keep rotated (by decide +kernel) q, keep rotated (by decide +kernel) k,
    keep rotated (by decide +kernel) weights, qr, kr⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.CandidateRotaryDonor
