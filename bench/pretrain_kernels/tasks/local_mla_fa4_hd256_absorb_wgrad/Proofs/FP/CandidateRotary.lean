import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidatePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateAttentionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateRotary

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent sixteen16 one16 queryWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore (tokens)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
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
private abbrev grad (s : State Word) := MemoryAs s "input1" 131072 (fun _ => bf plus16)

private structure DonorInputs (s : State Word) : Prop where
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
private theorem normalize (rest : Algebra Word) (s : State Word) (p : DonorInputs s) :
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
private theorem execute_donor (rest : Algebra Word) (s : State Word) (p : DonorInputs s) :
    ∃ t, Trace (arithmetic rest) limits (slice 90 176) s t ∧ query t ∧ coefficients t ∧
      MemoryAs t "candidate_vcat" 131072 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vcat_1" 16384 (fun _ => bf plus16) := by
  obtain ⟨b, normalized, q, k, weights⟩ := normalize rest s p
  obtain ⟨t, rotated, qr, kr⟩ := rotate rest b q k
  exact ⟨t, prepared_layout ▸ normalized.concat rotated,
    keep rotated (by decide +kernel) q, keep rotated (by decide +kernel) weights, qr, kr⟩

private abbrev candidateBody := CandidateFrontSource.targetBody
private abbrev candidateBounds := CandidateFrontSource.limits

structure Ready (s : State Word) : Prop where
  query : query s
  coefficients : MemoryAs s "candidate_vto_copy_20" 131072 (fun _ => bf keyLatent)
  queryRotary : MemoryAs s "candidate_vcat" 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s "candidate_vcat_1" 16384 (fun _ => bf plus16)
  keyHeads : MemoryAs s "candidate_vto_copy_16" 1835008 (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0
    then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))
  outputWeight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)
  gradient : grad s

private theorem continuation_frame :
    (["candidate_vto_copy_16", "candidate_vto_copy_6", "input1"] : List RegionName).all
      (fun r => ((candidateBody.drop 80).take 176).all (avoids r)) = Bool.true := by decide +kernel

private theorem keep_prepared {M : Algebra Word} {s t : State Word} {r : RegionName} {n : Nat}
    {v : Nat → Cell Word} (ran : Trace M candidateBounds ((candidateBody.drop 80).take 176) s t)
    (live : r ∈ (["candidate_vto_copy_16", "candidate_vto_copy_6", "input1"] : List RegionName))
    (before : MemoryAs s r n v) : MemoryAs t r n v :=
  fun i inside =>
    (preserved M r i _ (List.all_eq_true.mp continuation_frame r live) s t ran.ran).trans (before i inside)

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix.Inputs s)
    (gradient : grad s) : ∃ t, Trace (arithmetic rest) candidateBounds (candidateBody.take 256) s t ∧ Ready t := by
  obtain ⟨a, prepared, p⟩ := CandidatePreparation.execute rest s input gradient
  let rename := CandidateFrontSource.names
  let seed := relabel rename.symm a
  have donorReady : DonorInputs seed :=
    ⟨source_memory (names := rename) (source := "input0") (by decide +kernel) p.tokens,
      source_memory (names := rename) (source := "candidate_vto_copy") (by decide +kernel) p.queryWeight,
      source_memory (names := rename) (source := "candidate_vto_copy_1") (by decide +kernel) p.queryGain,
      source_memory (names := rename) (source := "candidate_vto_copy_2") (by decide +kernel) p.queryHeads,
      source_memory (names := rename) (source := "candidate_vto_copy_3") (by decide +kernel) p.keyWeight,
      source_memory (names := rename) (source := "candidate_vto_copy_4") (by decide +kernel) p.keyGain⟩
  obtain ⟨t, donorRun, q, weights, qr, kr⟩ := execute_donor rest seed donorReady
  have ran : Trace (arithmetic rest) candidateBounds ((candidateBody.drop 80).take 176)
      a (relabel rename t) := CandidateFrontSource.transport_rotary (arithmetic rest) a t donorRun
  have prefixRun := concatenate_prefix (limits := candidateBounds) (body := candidateBody)
    (offset := 80) (count := 176) prepared ran
  exact ⟨relabel rename t, prefixRun,
    ⟨target_memory (names := rename) (target := "candidate_vmm_1") (by decide +kernel) q,
      target_memory (names := rename) (target := "candidate_vto_copy_20") (by decide +kernel) weights,
      target_memory (names := rename) (target := "candidate_vcat") (by decide +kernel) qr,
      target_memory (names := rename) (target := "candidate_vcat_1") (by decide +kernel) kr,
      keep_prepared (M := arithmetic rest) (r := "candidate_vto_copy_16") ran (by decide) p.keyHeads,
      keep_prepared (M := arithmetic rest) (r := "candidate_vto_copy_6") ran (by decide) p.outputWeight,
      keep_prepared (M := arithmetic rest) (r := "input1") ran (by decide) p.gradient⟩⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateRotary
