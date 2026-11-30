import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateRawSource.Query
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dx.Proofs.FP.CandidateRawSource.Key
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.CandidateScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.CandidateProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceInitial

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateRaw

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model witnessRest headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_dx.CandidateScores (backend argument)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open CandidateRawSource (donorBody targetBody former limits slice names)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

abbrev DenseQuery (s : State Word) :=
  MemoryAs s "candidate_vmm_1" 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))

abbrev DenseKey (s : State Word) :=
  MemoryAs s "candidate_vmm_2" 147456 (fun i => bf (initialLatent (decide (i % 576 < 512))))

private theorem prefix_source : donorBody.take 80 = targetBody.take 80 := rfl

private theorem layout :
    targetBody.take 80 ++ (slice targetBody 80 10 ++ (slice targetBody 90 57 ++ slice targetBody 147 8)) =
      targetBody.take 155 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem read (rest : Algebra Word) (s t : State Word) (incoming : Inputs s)
    (whole : Trace (backend rest) limits (targetBody.take 155) s t) :
    DenseQuery t ∧ DenseKey t := by
  let M := backend rest
  let engine := witnessRest (withKeyWidth (argument rest))
  obtain ⟨p, known, packed⟩ := ProjectionCandidate.execute (withKeyWidth (argument rest)) s incoming
  obtain ⟨a, initial, remaining⟩ := split (pin whole layout.symm)
  have same : p = a := Option.some.inj ((pin known prefix_source).ran.symm.trans initial.ran)
  obtain ⟨b, sink, projections⟩ := split remaining
  obtain ⟨q, rawQuery, dense, _⟩ := QueryCandidate.execute (argument rest) (relabel names.symm b)
    (source_memory (names := names) (by decide +kernel) (keep sink (by decide +kernel) (same ▸ packed.queryWeight)))
    (source_memory (names := names) (by decide +kernel) (keep sink (by decide +kernel) (same ▸ packed.queryGain)))
    (source_memory (names := names) (by decide +kernel) (keep sink (by decide +kernel) (same ▸ packed.queryHeads)))
    (source_memory (names := names) (by decide +kernel) (keep sink (by decide +kernel) (same ▸ packed.tokens)))
  obtain ⟨k, exactQuery, exactKey⟩ := split projections
  have query := CandidateRawSource.Query.transport M b q rawQuery
  have sameQuery : relabel names q = k := Option.some.inj (query.ran.symm.trans exactQuery.ran)
  have beforeKey := sink.concat exactQuery
  have keyWeight : MemoryAs (relabel names.symm k) "candidate_vto_copy_3" 294912
      (fun i => bf (initialLatent (decide (i / 512 < 512 ∧ i % 512 = 0)))) := by
    have mapped := source_memory (names := names) (source := "candidate_vto_copy_3")
      (by decide +kernel) (keep beforeKey (by decide +kernel) (same ▸ packed.keyWeight))
    intro i inside
    have cell := mapped i inside
    by_cases active : i / 512 < 512 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true active, if_pos active, if_true] using cell
    · simpa only [initialLatent, decide_eq_false active, if_neg active, if_false] using cell
  obtain ⟨v, rawKey, _, key⟩ := VeriTile.Triton.FP.NonAbsorbWideScore.AbsorbKeyProjection.executeWordsCandidate26 engine former
    (relabel names.symm k)
    (source_memory (names := names) (by decide +kernel) (keep beforeKey (by decide +kernel) (same ▸ packed.tokens)))
    keyWeight (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have actualKey := CandidateRawSource.Key.transport M k v rawKey
  have sameKey : relabel names v = t := Option.some.inj (actualKey.ran.symm.trans exactKey.ran)
  exact ⟨keep exactKey (by decide +kernel) (sameQuery ▸ target_memory (names := names) rfl dense),
    sameKey ▸ target_memory (names := names) rfl key⟩

#axiomsClean read
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dx.CandidateRaw
