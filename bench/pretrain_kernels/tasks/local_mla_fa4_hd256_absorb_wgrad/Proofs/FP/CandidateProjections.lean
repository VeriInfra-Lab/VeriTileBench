import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.CandidateFrontSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateProjections

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateProjections

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_dsink
open CandidateFrontSource

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 5500000

private abbrev engine (rest : Algebra Word) := primitive (withBf16Sums (withKeyWidth rest))
private abbrev dsinkNames := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.names
private abbrev sinkSource := local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.upstream

abbrev Gradient (s : State Word) := MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)
abbrev Key (s : State Word) := MemoryAs s "candidate_vbmm_4" 393216
  (fun i => CandidateKeyProjection.outputWord (i % 1536))
abbrev Value (s : State Word) := MemoryAs s "candidate_vbmm_5" 524288
  (fun i => CandidateValueProjection.outputWord (i % 2048))

theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem layout :
    slice targetBody 256 8 ++ (slice targetBody 264 4 ++ slice targetBody 268 4) =
      slice targetBody 256 16 := rfl

attribute [local irreducible] relabel in
private theorem gradient (rest : Algebra Word) (s : State Word) (input : CandidateRotary.Ready s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 256 8) s t ∧ Gradient t := by
  let intermediate := relabel names.symm s
  let seed := relabel dsinkNames.symm intermediate
  have grad := source_memory (names := names) (source := "input1") (target := "input1")
    (by decide +kernel) input.gradient
  have weight := source_memory (names := names) (source := "candidate_vto_copy_6")
    (target := "candidate_vto_copy_6") (by decide +kernel) input.outputWeight
  obtain ⟨t, ran, words⟩ := CandidateGradientProjection.execute (engine rest) seed
    (source_memory (names := dsinkNames) (source := "input1") (by decide +kernel) grad)
    (source_memory (names := dsinkNames) (source := "candidate_vto_copy_6") (by decide +kernel) weight)
  let u := relabel dsinkNames t
  have observed := target_memory (names := dsinkNames) (source := "candidate_vmm_8")
    (target := "candidate_vmm_8") (by decide +kernel) words
  exact ⟨relabel names u,
    Projection.gradient (arithmetic rest) s u (sinkSource (arithmetic rest) intermediate t ran),
    target_memory (names := names) (source := "candidate_vmm_8") (target := "candidate_vmm_8")
      (by decide +kernel) observed⟩

private abbrev Coefficients (s : State Word) := MemoryAs s "candidate_vto_copy_20" 131072
  (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
private abbrev KeyHeads (s : State Word) := MemoryAs s "candidate_vto_copy_16" 1835008
  (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0
    then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16))

private theorem coefficient_input {s : State Word} (input : Coefficients s) :
    MemoryAs (relabel dsinkNames.symm (relabel names.symm s)) "candidate_vto_copy_22" 131072
      (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent) :=
  source_memory (names := dsinkNames) (source := "candidate_vto_copy_22") (by decide +kernel)
    (source_memory (names := names) (source := "candidate_vto_copy_22")
      (show names.regions "candidate_vto_copy_22" = "candidate_vto_copy_20" by decide +kernel) input)

private theorem key_heads_input {s : State Word} (input : KeyHeads s) :
    MemoryAs (relabel dsinkNames.symm (relabel names.symm s)) "candidate_vto_copy_5" 1835008
      (fun i => bf (if i / 512 % 448 = 0 ∧ i % 512 = 0
        then local_mla_fa4_absorb_fwd.ScoreWitness.keyWeight else plus16)) :=
  source_memory (names := dsinkNames) (source := "candidate_vto_copy_5")
    (show dsinkNames.regions "candidate_vto_copy_5" = "candidate_vto_copy_18" by decide +kernel)
    (source_memory (names := names) (source := "candidate_vto_copy_18") (by decide +kernel) input)

attribute [local irreducible] relabel in
private theorem key (rest : Algebra Word) (s : State Word) (coeff : Coefficients s) (heads : KeyHeads s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 264 4) s t ∧ Key t := by
  let intermediate := relabel names.symm s
  obtain ⟨t, ran, words⟩ := CandidateKeyProjection.execute (engine rest)
    (relabel dsinkNames.symm intermediate) (coefficient_input coeff) (key_heads_input heads)
  let u := relabel dsinkNames t
  have observed := target_memory (names := dsinkNames) (source := "candidate_vbmm_4")
    (target := "candidate_vbmm_4") (by decide +kernel) words
  exact ⟨relabel names u,
    Projection.key (arithmetic rest) s u
      (local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.absorbedKey (arithmetic rest) intermediate t ran),
    target_memory (names := names) (source := "candidate_vbmm_4") (target := "candidate_vbmm_4")
      (by decide +kernel) observed⟩

attribute [local irreducible] relabel in
private theorem value (rest : Algebra Word) (s : State Word) (coeff : Coefficients s) (heads : KeyHeads s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 268 4) s t ∧ Value t := by
  let intermediate := relabel names.symm s
  obtain ⟨t, ran, words⟩ := CandidateValueProjection.execute (engine rest)
    (relabel dsinkNames.symm intermediate) (coefficient_input coeff) (key_heads_input heads)
  let u := relabel dsinkNames t
  have observed := target_memory (names := dsinkNames) (source := "candidate_vbmm_5")
    (target := "candidate_vbmm_5") (by decide +kernel) words
  exact ⟨relabel names u,
    Projection.value (arithmetic rest) s u
      (local_mla_fa4_hd256_absorb_sink_wgrad.CandidateAttentionSource.values (arithmetic rest) intermediate t ran),
    target_memory (names := names) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5")
      (by decide +kernel) observed⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_wgrad.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateRotary.Ready s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 256 16) s t ∧ Gradient t ∧ Key t ∧ Value t := by
  obtain ⟨a, projected, upstream⟩ := gradient rest s input
  obtain ⟨b, keys, keyWords⟩ := key rest a
    (keep projected (by decide +kernel) input.coefficients)
    (keep projected (by decide +kernel) input.keyHeads)
  have prefixRun := projected.concat keys
  obtain ⟨t, values, valueWords⟩ := value rest b
    (keep prefixRun (by decide +kernel) input.coefficients)
    (keep prefixRun (by decide +kernel) input.keyHeads)
  have remaining := keys.concat values
  exact ⟨t, layout ▸ projected.concat remaining,
    keep remaining (by decide +kernel) upstream, keep values (by decide +kernel) keyWords, valueWords⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.CandidateProjections
