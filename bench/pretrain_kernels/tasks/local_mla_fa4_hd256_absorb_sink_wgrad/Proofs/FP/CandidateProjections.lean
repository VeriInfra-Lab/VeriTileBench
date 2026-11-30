import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.CandidateRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateExecutionPrefix

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateProjections

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_hd256_absorb_sink_dsink
open ReferenceProbabilities (arithmetic)
open CandidateAttentionSource (names)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 19000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count
private abbrev machine (rest : Algebra Word) := primitive (withBf16Sums (withKeyWidth rest))

abbrev Gradient (s : State Word) := MemoryAs s "candidate_vmm_8" 524288 (fun _ => bf plus16)
abbrev Key (s : State Word) := MemoryAs s "candidate_vbmm_4" 393216
  (fun i => CandidateKeyProjection.outputWord (i % 1536))
abbrev Value (s : State Word) := MemoryAs s "candidate_vbmm_5" 524288
  (fun i => CandidateValueProjection.outputWord (i % 2048))

private theorem keep {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {f : Nat → Cell Word}
    (ran : Trace M limits code s t) (frame : code.all (avoids r) = Bool.true)
    (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ frame s t ran.ran).trans (word i live)

private theorem layout : slice 266 8 ++ (slice 274 4 ++ slice 278 4) = slice 266 16 := rfl

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateRotary.Ready s) :
    ∃ t, Trace (arithmetic rest) limits (slice 266 16) s t ∧ Gradient t ∧ Key t ∧ Value t := by
  let seed := relabel names.symm s
  obtain ⟨p, oldProjection, projectionWords⟩ := CandidateGradientProjection.execute (machine rest) seed
    (source_memory (names := names) (source := "input1") (by decide +kernel) input.gradient)
    (source_memory (names := names) (source := "candidate_vto_copy_6") (by decide +kernel) input.outputWeight)
  let a := relabel names p
  have projection := CandidateAttentionSource.upstream (arithmetic rest) s p oldProjection
  have projected : Gradient a :=
    target_memory (names := names) (target := "candidate_vmm_8") (by decide +kernel) projectionWords
  let kSeed := relabel names.symm a
  obtain ⟨k, oldKey, keyWords⟩ := CandidateKeyProjection.execute (machine rest) kSeed
    (source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel)
      (keep projection (by decide +kernel) input.coefficients))
    (source_memory (names := names) (source := "candidate_vto_copy_5") (by decide +kernel)
      (keep projection (by decide +kernel) input.keyHeads))
  let b := relabel names k
  have keys := CandidateAttentionSource.absorbedKey (arithmetic rest) a k oldKey
  have keyWord : Key b :=
    target_memory (names := names) (target := "candidate_vbmm_4") (by decide +kernel) keyWords
  have before := projection.concat keys
  let vSeed := relabel names.symm b
  obtain ⟨v, oldValue, valueWords⟩ := CandidateValueProjection.execute (machine rest) vSeed
    (source_memory (names := names) (source := "candidate_vto_copy_22") (by decide +kernel)
      (keep before (by decide +kernel) input.coefficients))
    (source_memory (names := names) (source := "candidate_vto_copy_5") (by decide +kernel)
      (keep before (by decide +kernel) input.keyHeads))
  have values := CandidateAttentionSource.values (arithmetic rest) b v oldValue
  have remaining := keys.concat values
  exact ⟨relabel names v, layout ▸ projection.concat remaining,
    keep remaining (by decide +kernel) projected, keep values (by decide +kernel) keyWord,
    target_memory (names := names) (target := "candidate_vbmm_5") (by decide +kernel) valueWords⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateProjections
