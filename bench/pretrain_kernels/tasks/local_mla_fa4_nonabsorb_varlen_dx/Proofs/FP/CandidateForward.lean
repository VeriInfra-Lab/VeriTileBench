import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateStemSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateAnglesSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateAfterStemSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateForwardSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidatePackDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateActivation
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateStem

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent one16 keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (finite_keep)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev slice (offset count : Nat) := (body.drop offset).take count

private theorem stem_layout : body.take 80 ++ (slice 80 64 ++ slice 144 106) = body.take 250 := rfl

private theorem source_inputs {s : State Word} (data : Inputs s) :
    Inputs (relabel CandidateStemSource.names.symm s) :=
  ⟨source_memory (by decide +kernel) data.input,
    source_memory (by decide +kernel) data.queryProjection,
    source_memory (by decide +kernel) data.queryGain,
    source_memory (by decide +kernel) data.queryHeads,
    source_memory (by decide +kernel) data.keyProjection,
    source_memory (by decide +kernel) data.keyGain,
    source_memory (by decide +kernel) data.keyHeads,
    source_memory (by decide +kernel) data.outputWeight⟩

private theorem finite_at {s : State Word} {p : Renaming} {old new : RegionName}
    (port : p.regions old = new) (values : FiniteMemory s old 8192) :
    FiniteMemory (relabel p s) new 8192 := by
  intro i live
  obtain ⟨word, cell, well⟩ := values i live
  have same := relabel_mem p s old i
  rw [port] at same
  exact ⟨word, same.trans cell, well⟩

structure Projected (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  normalized : MemoryAs s "candidate_vto_copy_21" 32768 (fun _ => bf one16)
  headWeights : MemoryAs s "candidate_vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  cosine : FiniteMemory s "candidate_vto_copy_14" 8192
  sine : FiniteMemory s "candidate_vto_copy_15" 8192

attribute [local irreducible] Kernels.candidate relabel in
theorem project (cfg : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend cfg) bounds (body.take 250) s t ∧ Projected t := by
  let n := CandidateStemSource.names
  let m := CandidateAnglesSource.names
  obtain ⟨t, old, cells⟩ := local_mla_fa4_nonabsorb_varlen_fwd.CandidateStem.execute cfg
    (relabel n.symm s) (source_inputs input)
  let actual := relabel n t
  have whole := CandidateStemSource.execute (backend cfg) s t old
  obtain ⟨a, _, rest⟩ := split (pin whole stem_layout.symm)
  obtain ⟨b, geometry, last⟩ := split rest
  obtain ⟨q, ran, cos, sin⟩ := local_mla_fa4_nonabsorb_varlen_wgrad.FullGeometry.execute cfg (relabel m.symm a)
  have bound := CandidateAnglesSource.Slice.execute (backend cfg) a q ran
  have same : relabel m q = b := Option.some.inj (bound.ran.symm.trans geometry.ran)
  have cosines : FiniteMemory b "candidate_vto_copy_14" 8192 :=
    same ▸ finite_at (p := m) (by decide +kernel) cos
  have sines : FiniteMemory b "candidate_vto_copy_15" 8192 :=
    same ▸ finite_at (p := m) (by decide +kernel) sin
  exact ⟨actual, whole,
    ⟨target_memory (names := n) (by decide +kernel) cells.query,
      target_memory (names := n) (by decide +kernel) cells.rawKey,
      target_memory (names := n) (by decide +kernel) cells.normalized,
      target_memory (names := n) (by decide +kernel) cells.headWeights,
      target_memory (names := n) (by decide +kernel) cells.outputWeights,
      finite_keep last (by decide +kernel) cosines, finite_keep last (by decide +kernel) sines⟩⟩

attribute [local irreducible] Kernels.candidate relabel in
theorem pack (cfg : Algebra Word) (s : State Word) (data : Projected s) :
    ∃ t, Trace (backend cfg) bounds (slice 250 88) s t ∧
      local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.Packed (relabel CandidateForwardSource.names.symm t) := by
  let n := CandidateAfterStemSource.names
  let m := CandidateForwardSource.names
  obtain ⟨t, trace, words⟩ := CandidatePackDonor.execute cfg (relabel n.symm s)
    (source_memory (names := n) (by decide +kernel) data.query)
    (source_memory (names := n) (by decide +kernel) data.key)
    (source_memory (names := n) (by decide +kernel) data.normalized)
    (source_memory (names := n) (by decide +kernel) data.headWeights)
    (source_memory (names := n) (by decide +kernel) data.output)
    (finite_at (p := n.symm) (by decide +kernel) data.cosine)
    (finite_at (p := n.symm) (by decide +kernel) data.sine)
  let start := relabel n t
  have run := CandidateAfterStemSource.execute (backend cfg) s t trace
  have qPort : n.regions "candidate_vcat_6" = "candidate_vcat_6" := by decide +kernel
  have kPort : n.regions "candidate_vcat_7" = "candidate_vcat_7" := by decide +kernel
  have qSource : m.symm.regions "candidate_vcat_6" = "candidate_vcat_6" := by decide +kernel
  have kSource : m.symm.regions "candidate_vcat_7" = "candidate_vcat_7" := by decide +kernel
  exact ⟨start, run, ⟨
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score qSource
      (local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score qPort words.query),
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score kSource
      (local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score kPort words.key),
    source_memory (names := m) (by decide +kernel : m.regions "candidate_vbmm_1" = "candidate_vbmm_1")
      (target_memory (names := n) (by decide +kernel) words.values),
    source_memory (names := m) (by decide +kernel : m.regions "candidate_vto_copy_6" = "candidate_vto_copy_6")
      (target_memory (names := n) (by decide +kernel) words.output),
    source_memory (names := m) (by decide +kernel : m.regions "candidate_vto_copy_22" = "candidate_vto_copy_21")
      (target_memory (names := n) (by decide +kernel) words.normalized)⟩⟩

#axiomsClean project
#axiomsClean pack

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateForward
