import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseQueryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseKey.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.ReferenceSparseValue.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseKey.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.CandidateSparseValue.Block
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.CandidateKeyValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseKeyValue

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf witnessRest model headLane)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (region)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open SparseQueryPrefix (backend)

noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 22000000
attribute [local irreducible] relabel

private abbrev primitive (rest : Algebra Word) := witnessRest (withKeyWidth rest)

private theorem retain {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    {r : RegionName} {n : Nat} {words : Nat → Cell Word}
    (ran : Trace M BufferBounds.bounds code s t) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs s r n words) : MemoryAs t r n words :=
  fun i bound => (preserved M r i code frame s t ran.ran).trans (data i bound)

structure Readback (scratch : String) (keys values : RegionName) (s : State Word) : Prop where
  query : MemoryAs s (region scratch "vmm_1") 393216
    (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  queryRotary : MemoryAs s (region scratch "vcat") 131072 (fun _ => bf plus16)
  keyRotary : MemoryAs s (region scratch "vcat_1") 16384 (fun _ => bf plus16)
  key : MemoryAs s keys 262144 (fun i => Key.outputWord (i % 1024))
  value : MemoryAs s values 262144 (fun _ => bf plus16)
  normalized : MemoryAs s (region scratch "vto_copy_20") 131072
    (fun _ => bf local_mla_fa4_absorb_fwd.ScoreWitness.keyLatent)
  outputWeight : MemoryAs s (region scratch "vto_copy_6") 524288
    (fun i => bf (SparseGradientProjection.projectedWeight i))

theorem original (rest : Algebra Word) (s : State Word) (input : SparseCandidateParameters.Inputs s) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 264) s t ∧
      Readback "" "vbmm" "vbmm_1" t := by
  obtain ⟨a, front, prepared⟩ := SparseQueryPrefix.original rest s input
  let keyNames := ReferenceSparseKey.names
  let valueNames := ReferenceSparseValue.names
  obtain ⟨k, keyRun, keyWords⟩ := Key.execute (primitive rest) (relabel keyNames.symm a)
    (source_memory (names := keyNames) (by decide +kernel) prepared.rotation.normalized)
    (source_memory (names := keyNames) (by decide +kernel) prepared.keyHeads)
  let b := relabel keyNames k
  have key := ReferenceSparseKey.Block.transport (backend rest) a k keyRun
  have latent := retain key (by decide +kernel) prepared.rotation.normalized
  have weight := retain key (by decide +kernel) prepared.keyHeads
  obtain ⟨v, valueRun, valueWords⟩ := Value.execute (primitive rest) (relabel valueNames.symm b)
    (source_memory (names := valueNames) (by decide +kernel) latent)
    (source_memory (names := valueNames) (by decide +kernel) weight)
  have value := ReferenceSparseValue.Block.transport (backend rest) b v valueRun
  have both := key.concat value
  have keys := target_memory (names := keyNames) (source := "candidate_vbmm_4") (target := "vbmm")
    (by decide +kernel) keyWords
  have values := target_memory (names := valueNames) (source := "candidate_vbmm_5") (target := "vbmm_1")
    (by decide +kernel) valueWords
  have first := concatenate_prefix (body := Kernels.original.surfaceBody) (offset := 256) (count := 4) front key
  exact ⟨relabel valueNames v, concatenate_prefix (body := Kernels.original.surfaceBody)
    (offset := 260) (count := 4) first value,
    ⟨retain both (by decide +kernel) prepared.rotation.query,
     retain both (by decide +kernel) prepared.rotation.queryRotary,
     retain both (by decide +kernel) prepared.rotation.keyRotary,
     retain value (by decide +kernel) keys, values,
     retain both (by decide +kernel) prepared.rotation.normalized,
     retain both (by decide +kernel) prepared.outputWeight⟩⟩

theorem candidate (rest : Algebra Word) (s : State Word)
    (input : SparseCandidateParameters.Inputs s)
    (gradient : MemoryAs s "input1" 131072 (fun i => bf (SparseUpstream.upstream i))) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (Kernels.candidate.surfaceBody.take 272) s t ∧
      Readback "candidate_" "candidate_vbmm_4" "candidate_vbmm_5" t ∧
      MemoryAs t "candidate_vmm_8" 262144 (fun i => bf (SparseGradientProjection.projectedGradient i)) := by
  obtain ⟨a, front, prepared⟩ := SparseQueryPrefix.candidate rest s input
  obtain ⟨u, gradientRun, gradientWords⟩ := SparseGradientProjection.candidate (primitive rest) a
    (retain front (by decide +kernel) gradient) prepared.outputWeight
  let keyNames := CandidateSparseKey.names
  let valueNames := CandidateSparseValue.names
  have latent := retain gradientRun (by decide +kernel) prepared.rotation.normalized
  have weight := retain gradientRun (by decide +kernel) prepared.keyHeads
  obtain ⟨k, keyRun, keyWords⟩ := Key.execute (primitive rest) (relabel keyNames.symm u)
    (source_memory (names := keyNames) (by decide +kernel) latent)
    (source_memory (names := keyNames) (by decide +kernel) weight)
  let b := relabel keyNames k
  have key := CandidateSparseKey.Block.transport (backend rest) u k keyRun
  obtain ⟨v, valueRun, valueWords⟩ := Value.execute (primitive rest) (relabel valueNames.symm b)
    (source_memory (names := valueNames) (by decide +kernel) (retain key (by decide +kernel) latent))
    (source_memory (names := valueNames) (by decide +kernel) (retain key (by decide +kernel) weight))
  have value := CandidateSparseValue.Block.transport (backend rest) b v valueRun
  have both := key.concat value
  have all := gradientRun.concat both
  have keys := target_memory (names := keyNames) (source := "candidate_vbmm_4") (target := "candidate_vbmm_4")
    (by decide +kernel) keyWords
  have values := target_memory (names := valueNames) (source := "candidate_vbmm_5") (target := "candidate_vbmm_5")
    (by decide +kernel) valueWords
  have throughGradient := concatenate_prefix (body := Kernels.candidate.surfaceBody)
    (offset := 256) (count := 8) front gradientRun
  have throughKey := concatenate_prefix (body := Kernels.candidate.surfaceBody)
    (offset := 264) (count := 4) throughGradient key
  exact ⟨relabel valueNames v, concatenate_prefix (body := Kernels.candidate.surfaceBody)
    (offset := 268) (count := 4) throughKey value,
    ⟨retain all (by decide +kernel) prepared.rotation.query,
     retain all (by decide +kernel) prepared.rotation.queryRotary,
     retain all (by decide +kernel) prepared.rotation.keyRotary,
     retain value (by decide +kernel) keys, values,
     retain all (by decide +kernel) prepared.rotation.normalized,
     retain all (by decide +kernel) prepared.outputWeight⟩,
    retain both (by decide +kernel) gradientWords⟩

#axiomsClean original
#axiomsClean candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseKeyValue
