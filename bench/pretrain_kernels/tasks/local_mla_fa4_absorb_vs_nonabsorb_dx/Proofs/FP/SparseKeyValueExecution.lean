import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceStart
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseKeyValueSource
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseOverflowProjectionSource

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyValueExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (region)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseCandidateParameters (Inputs)
open local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseGradientProjection (projectedWeight)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open SparseQueryComputation (backend)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

private theorem actualMemory {s : State Word} {names : Renaming} {src dst : RegionName}
    {n : Nat} {words : Nat → Cell Word} (mapped : names.regions src = dst)
    (source : MemoryAs (relabel names.symm s) src n words) : MemoryAs s dst n words := by
  have found := target_memory (names := names) mapped source
  rwa [relabel_inverse names s] at found

private theorem keep {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (prior : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i bound => (preserved M r i code frame s t ran.ran).trans (prior i bound)

structure Ready (scratch : String) (keys values : RegionName) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vmm_1") 393216 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s (region scratch "vcat") 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s (region scratch "vcat_1") 16384 (fun _ => bf plus16)
  key : MemoryAs s keys 262144 (fun i => Key.outputWord (i % 1024))
  value : MemoryAs s values 262144 (fun _ => bf plus16)
  normalized : MemoryAs s (region scratch "vto_copy_19") 131072 (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288 (fun i => bf (projectedWeight i))

attribute [local irreducible] relabel in
theorem original (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 264) s t ∧
      Ready "" "vbmm" "vbmm_1" t := by
  let M := witnessRest (withKeyWidth rest)
  let names := SparseReferenceStart.names
  obtain ⟨a, front, prepared⟩ := SparseReferenceStart.execute rest s input
  have latent := actualMemory (names := names) (dst := "vto_copy_19")
    (by decide +kernel) prepared.rotation.normalized
  have coefficient := actualMemory (names := names) (dst := "vto_copy_5")
    (by decide +kernel) prepared.keyHeads
  have outputWeight := actualMemory (names := names) (dst := "vto_copy_6")
    (by decide +kernel) prepared.outputWeight
  obtain ⟨k, key, keys⟩ := SparseKeyValueSource.reference_key M a latent coefficient
  have beforeValue := key
  obtain ⟨t, value, values⟩ := SparseKeyValueSource.reference_value M k
    (keep beforeValue (by decide +kernel) latent) (keep beforeValue (by decide +kernel) coefficient)
  have tail := beforeValue.concat value
  have q := actualMemory (names := names) (dst := "vmm_1") (by decide +kernel) prepared.rotation.query
  have qr := actualMemory (names := names) (dst := "vcat") (by decide +kernel) prepared.rotation.queryRotary
  have kr := actualMemory (names := names) (dst := "vcat_1") (by decide +kernel) prepared.rotation.keyRotary
  have whole := front.concat tail
  have layout : Kernels.original.surfaceBody.take 256 ++ ((Kernels.original.surfaceBody.drop 256).take 4 ++ (Kernels.original.surfaceBody.drop 260).take 4) =
      Kernels.original.surfaceBody.take 264 := rfl
  exact ⟨t, pin whole layout,
    ⟨keep tail (by decide +kernel) q, keep tail (by decide +kernel) qr,
      keep tail (by decide +kernel) kr, keep value (by decide +kernel) keys, values,
      keep tail (by decide +kernel) latent, keep tail (by decide +kernel) outputWeight⟩⟩

attribute [local irreducible] relabel in
theorem candidate (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (dy : MemoryAs s "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 272) s t ∧
      Ready "candidate_" "candidate_vbmm_4" "candidate_vbmm_5" t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun i => bf (SparseOverflowWords.projected i)) := by
  let M := witnessRest (withKeyWidth rest)
  let names := CandidateOverflowPrefix.names
  obtain ⟨a, front, prepared⟩ := SparseQueryComputation.candidate rest s input
  have latent := actualMemory (names := names) (dst := "candidate_vto_copy_19")
    (by decide +kernel) prepared.rotation.normalized
  have coefficient := actualMemory (names := names) (dst := "candidate_vto_copy_5")
    (by decide +kernel) prepared.keyHeads
  have outputWeight := actualMemory (names := names) (dst := "candidate_vto_copy_6")
    (by decide +kernel) prepared.outputWeight
  obtain ⟨b, project, gradient⟩ := SparseOverflowProjectionSource.candidate M a
    (keep front (by decide +kernel) dy) outputWeight
  obtain ⟨k, key, keys⟩ := SparseKeyValueSource.candidate_key M b
    (keep project (by decide +kernel) latent) (keep project (by decide +kernel) coefficient)
  have beforeValue := project.concat key
  obtain ⟨t, value, values⟩ := SparseKeyValueSource.candidate_value M k
    (keep beforeValue (by decide +kernel) latent) (keep beforeValue (by decide +kernel) coefficient)
  have tail := beforeValue.concat value
  have q := actualMemory (names := names) (dst := "candidate_vmm_1") (by decide +kernel) prepared.rotation.query
  have qr := actualMemory (names := names) (dst := "candidate_vcat") (by decide +kernel) prepared.rotation.queryRotary
  have kr := actualMemory (names := names) (dst := "candidate_vcat_1") (by decide +kernel) prepared.rotation.keyRotary
  have whole := front.concat tail
  have layout : Kernels.candidate.surfaceBody.take 256 ++ (((Kernels.candidate.surfaceBody.drop 256).take 8 ++ (Kernels.candidate.surfaceBody.drop 264).take 4) ++
      (Kernels.candidate.surfaceBody.drop 268).take 4) =
      Kernels.candidate.surfaceBody.take 272 := rfl
  exact ⟨t, pin whole layout,
    ⟨keep tail (by decide +kernel) q, keep tail (by decide +kernel) qr,
      keep tail (by decide +kernel) kr, keep value (by decide +kernel) keys, values,
      keep tail (by decide +kernel) latent, keep tail (by decide +kernel) outputWeight⟩,
    keep (key.concat value) (by decide +kernel) gradient⟩

#axiomsClean original
#axiomsClean candidate
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyValueExecution
