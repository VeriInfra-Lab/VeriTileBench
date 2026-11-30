import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseKeyValue

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyValueSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_sink_dsink.CandidateKeyValue
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 11000000
attribute [local irreducible] Transfers

private def registers (donor target : String) : List (RegName × RegName) :=
  let suffixes := ["_col", "_group", "_lane", "_left", "_right", "_row", "_value"]
  let forward := suffixes.map (fun suffix => (donor ++ suffix, target ++ suffix))
  forward ++ forward.map Prod.swap

private def regions (forward : List (RegionName × RegionName)) : List (RegionName × RegionName) :=
  forward ++ forward.map Prod.swap

private abbrev donor := local_mla_fa4_absorb_sink_dsink.Kernels.candidate.surfaceBody
private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev limits := BufferBounds.bounds
private abbrev slice (src : List ComputeStmt) (offset : Nat) := (src.drop offset).take 4

private def reference_keyNames : Renaming :=
  ⟨equivalence (registers "r52" "r49") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    equivalence (regions [("candidate_vto_copy_22", "vto_copy_19"), ("candidate_vto_copy_5", "vto_copy_5"), ("candidate_vbmm_4", "vbmm")])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev reference_keyCode := slice Kernels.original.surfaceBody 256

private theorem reference_key_binding : ProgramCorrespondence reference_keyNames (slice donor 274) reference_keyCode := by
  prove_reduction_correspondence

private theorem reference_key_capacity (r : RegionName)
    (seen : r ∈ (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_4"] : List RegionName)) :
    former r = sourceBounds reference_keyNames limits r := by
  have checked : (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_4"] : List RegionName).all
      (fun port => decide (former port = sourceBounds reference_keyNames limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r seen)

private theorem reference_key_safe (M : Algebra Word) :
    Transfers M former (sourceBounds reference_keyNames limits) (slice donor 274) := by
  prove_bound_transfer reference_key_capacity

attribute [local irreducible] relabel in
theorem reference_key (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits reference_keyCode s t ∧
      MemoryAs t "vbmm" 262144 (fun i => Key.outputWord (i % 1024)) := by
  let names := reference_keyNames
  obtain ⟨t, ran, words⟩ := Key.execute M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) latent)
    (source_memory (names := names) (by decide +kernel) weights)
  have safe := trace (model M) former (sourceBounds names limits) _ (reference_key_safe _) _ ran.safe
  have verified := reference_key_binding.transfer_trace (model M) limits s t ran.ran safe
  exact ⟨relabel names t, verified, target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean reference_key

private def reference_valueNames : Renaming :=
  ⟨equivalence (registers "r53" "r50") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    equivalence (regions [("candidate_vto_copy_22", "vto_copy_19"), ("candidate_vto_copy_5", "vto_copy_5"), ("candidate_vbmm_5", "vbmm_1")])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev reference_valueCode := slice Kernels.original.surfaceBody 260

private theorem reference_value_binding : ProgramCorrespondence reference_valueNames (slice donor 278) reference_valueCode := by
  prove_reduction_correspondence

private theorem reference_value_capacity (r : RegionName)
    (seen : r ∈ (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_5"] : List RegionName)) :
    former r = sourceBounds reference_valueNames limits r := by
  have checked : (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_5"] : List RegionName).all
      (fun port => decide (former port = sourceBounds reference_valueNames limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r seen)

private theorem reference_value_safe (M : Algebra Word) :
    Transfers M former (sourceBounds reference_valueNames limits) (slice donor 278) := by
  prove_bound_transfer reference_value_capacity

attribute [local irreducible] relabel in
theorem reference_value (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits reference_valueCode s t ∧
      MemoryAs t "vbmm_1" 262144 (fun i => Value.outputWord (i % 1024)) := by
  let names := reference_valueNames
  obtain ⟨t, ran, words⟩ := Value.execute M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) latent)
    (source_memory (names := names) (by decide +kernel) weights)
  have safe := trace (model M) former (sourceBounds names limits) _ (reference_value_safe _) _ ran.safe
  have verified := reference_value_binding.transfer_trace (model M) limits s t ran.ran safe
  exact ⟨relabel names t, verified, target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean reference_value

private def candidate_keyNames : Renaming :=
  ⟨equivalence (registers "r52" "r50") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    equivalence (regions [("candidate_vto_copy_22", "candidate_vto_copy_19")])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev candidate_keyCode := slice Kernels.candidate.surfaceBody 264

private theorem candidate_key_binding : ProgramCorrespondence candidate_keyNames (slice donor 274) candidate_keyCode := by
  prove_reduction_correspondence

private theorem candidate_key_capacity (r : RegionName)
    (seen : r ∈ (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_4"] : List RegionName)) :
    former r = sourceBounds candidate_keyNames limits r := by
  have checked : (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_4"] : List RegionName).all
      (fun port => decide (former port = sourceBounds candidate_keyNames limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r seen)

private theorem candidate_key_safe (M : Algebra Word) :
    Transfers M former (sourceBounds candidate_keyNames limits) (slice donor 274) := by
  prove_bound_transfer candidate_key_capacity

attribute [local irreducible] relabel in
theorem candidate_key (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits candidate_keyCode s t ∧
      MemoryAs t "candidate_vbmm_4" 262144 (fun i => Key.outputWord (i % 1024)) := by
  let names := candidate_keyNames
  obtain ⟨t, ran, words⟩ := Key.execute M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) latent)
    (source_memory (names := names) (by decide +kernel) weights)
  have safe := trace (model M) former (sourceBounds names limits) _ (candidate_key_safe _) _ ran.safe
  have verified := candidate_key_binding.transfer_trace (model M) limits s t ran.ran safe
  exact ⟨relabel names t, verified, target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean candidate_key

private def candidate_valueNames : Renaming :=
  ⟨equivalence (registers "r53" "r51") (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    equivalence (regions [("candidate_vto_copy_22", "candidate_vto_copy_19")])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev candidate_valueCode := slice Kernels.candidate.surfaceBody 268

private theorem candidate_value_binding : ProgramCorrespondence candidate_valueNames (slice donor 278) candidate_valueCode := by
  prove_reduction_correspondence

private theorem candidate_value_capacity (r : RegionName)
    (seen : r ∈ (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_5"] : List RegionName)) :
    former r = sourceBounds candidate_valueNames limits r := by
  have checked : (["candidate_vto_copy_22", "candidate_vto_copy_5", "candidate_vbmm_5"] : List RegionName).all
      (fun port => decide (former port = sourceBounds candidate_valueNames limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r seen)

private theorem candidate_value_safe (M : Algebra Word) :
    Transfers M former (sourceBounds candidate_valueNames limits) (slice donor 278) := by
  prove_bound_transfer candidate_value_capacity

attribute [local irreducible] relabel in
theorem candidate_value (M : Algebra Word) (s : State Word)
    (latent : MemoryAs s "candidate_vto_copy_19" 131072 (fun _ => bf ScoreWitness.keyLatent))
    (weights : MemoryAs s "candidate_vto_copy_5" 1048576
      (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))) :
    ∃ t, Trace (model M) limits candidate_valueCode s t ∧
      MemoryAs t "candidate_vbmm_5" 262144 (fun i => Value.outputWord (i % 1024)) := by
  let names := candidate_valueNames
  obtain ⟨t, ran, words⟩ := Value.execute M (relabel names.symm s)
    (source_memory (names := names) (by decide +kernel) latent)
    (source_memory (names := names) (by decide +kernel) weights)
  have safe := trace (model M) former (sourceBounds names limits) _ (candidate_value_safe _) _ ran.safe
  have verified := candidate_value_binding.transfer_trace (model M) limits s t ran.ran safe
  exact ⟨relabel names t, verified, target_memory (names := names) (by decide +kernel) words⟩

#axiomsClean candidate_value

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyValueSource
