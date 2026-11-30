import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullGeometry
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullQuerySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullKeySource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.FullKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FullCandidateRotation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateRotationFull

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep zero_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 3300000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev chunk (atIndex n : Nat) := (body.drop atIndex).take n

private theorem layout : chunk 250 35 ++ chunk 285 35 = chunk 250 70 := rfl

private theorem moved_zero {s : State Word} {m : Renaming} {d r : RegionName} {n : Nat}
    (named : m.regions r = d) (data : ZeroMemory s r n) : ZeroMemory (relabel m s) d n := by
  intro i h
  obtain ⟨sign, word⟩ := data i h
  have read := relabel_mem m s r i
  rw [named] at read
  exact ⟨sign, read.trans word⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (cos : FiniteMemory s "candidate_vto_copy_14" 8192) (sin : FiniteMemory s "candidate_vto_copy_15" 8192) :
    ∃ t, Trace (backend rest) bounds (chunk 250 70) s t ∧
      ZeroMemory t "candidate_vcat_4" 65536 ∧ ZeroMemory t "candidate_vcat_5" 8192 := by
  let M := backend rest
  let q := FullQuerySource.names
  let k := FullKeySource.names
  have queryPort : q.regions "vmm_1" = "candidate_vmm_1" := by decide +kernel
  have qCos : q.symm.regions "candidate_vto_copy_14" = "vto_copy_17" := by decide +kernel
  have qSin : q.symm.regions "candidate_vto_copy_15" = "vto_copy_18" := by decide +kernel
  obtain ⟨a, ra, qzero, _⟩ := local_mla_fa4_absorb_varlen_dx.FullRotationRun.Query.execute rest Bool.false
    (relabel q.symm s) (source_memory (names := q) queryPort query)
    (FullGeometry.move_finite qCos cos) (FullGeometry.move_finite qSin sin)
  have first := FullQuerySource.Slice.execute M s a ra
  have keyPort : k.regions "vmm_2" = "candidate_vmm_2" := by decide +kernel
  have kCos : k.symm.regions "candidate_vto_copy_14" = "vto_copy_17" := by decide +kernel
  have kSin : k.symm.regions "candidate_vto_copy_15" = "vto_copy_18" := by decide +kernel
  obtain ⟨t, rb, kzero, _⟩ := FullKeyRotation.Key.execute rest Bool.false (relabel k.symm (relabel q a))
    (source_memory (names := k) keyPort (keep first (by decide +kernel) key))
    (FullGeometry.move_finite kCos (finite_keep first (by decide +kernel) cos))
    (FullGeometry.move_finite kSin (finite_keep first (by decide +kernel) sin))
  have next := FullKeySource.Slice.execute M (relabel q a) t rb
  have qOut : q.regions "vcat_5" = "candidate_vcat_4" := by decide +kernel
  have kOut : k.regions "vcat_6" = "candidate_vcat_5" := by decide +kernel
  exact ⟨relabel k t, pin (first.concat next) layout,
    zero_keep next (by decide +kernel) (moved_zero qOut qzero), moved_zero kOut kzero⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.CandidateRotationFull
