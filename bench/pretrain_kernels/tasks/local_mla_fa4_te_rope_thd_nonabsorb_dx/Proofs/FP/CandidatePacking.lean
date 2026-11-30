import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateProjected
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidatePackDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidatePackSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateSegmentSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidatePacking

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf one16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_dx.CandidateScorePack (ScoreWords)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_varlen_dx.CandidateTail (segmentConfiguration same_machine)

noncomputable section
set_option maxRecDepth 40500
set_option maxHeartbeats 14000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev bounds := BufferBounds.bounds
private abbrev chunk (start count : Nat) := (body.drop start).take count
private abbrev m := CandidateSegmentSource.names
private abbrev n := local_mla_fa4_nonabsorb_varlen_dx.CandidateForwardSource.names

private theorem zero_at {names : Renaming} {s : State Word} {src dst : RegionName} {count : Nat}
    (isNamed : names.regions src = dst) (word : ZeroMemory s src count) :
    ZeroMemory (relabel names s) dst count := by
  intro i live
  obtain ⟨sign, current⟩ := word i live
  have read := relabel_mem names s src i
  rw [isNamed] at read
  exact ⟨sign, read.trans current⟩

private theorem score_at {names : Renaming} {s : State Word} {src dst : RegionName} {can : Bool}
    (isNamed : names.regions src = dst) (data : ScoreWords s src can) :
    ScoreWords (relabel names s) dst can :=
  local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.moved_score isNamed data

private theorem phase_memory {s : State Word} {src mid dst : RegionName} {count : Nat} {word : Nat → Cell Word}
    (outer : m.regions mid = dst) (inner : n.regions src = mid) (data : MemoryAs s dst count word) :
    MemoryAs (relabel n.symm (relabel m.symm s)) src count word :=
  source_memory (names := n) inner (source_memory (names := m) outer data)

attribute [local irreducible] Kernels.candidate relabel in
private theorem pack (cfg : Algebra Word) (s : State Word) (data : CandidateProjected.Result s)
    (qZero : ZeroMemory s "candidate_vadd_5" 65536) (kZero : ZeroMemory s "candidate_vadd_6" 8192) :
    ∃ t, Trace (backend cfg) bounds (chunk 311 18) s t ∧
      local_mla_fa4_nonabsorb_varlen_wgrad.CandidatePacking.Packed (relabel n.symm (relabel m.symm t)) := by
  let p := CandidatePackSource.names
  have fields : local_mla_fa4_te_rope_thd_nonabsorb_wgrad.CandidateProjected.Result (relabel p.symm s) :=
    ⟨source_memory (names := p) (by decide +kernel) data.query,
      source_memory (names := p) (by decide +kernel) data.key,
      source_memory (names := p) (by decide +kernel) data.norm,
      source_memory (names := p) (by decide +kernel) data.heads,
      source_memory (names := p) (by decide +kernel) data.output⟩
  obtain ⟨t, bodyRun, words⟩ := CandidatePackDonor.execute cfg (relabel p.symm s) fields
    (zero_at (names := p.symm) (by decide +kernel) qZero)
    (zero_at (names := p.symm) (by decide +kernel) kZero)
  have run := CandidatePackSource.execute (backend cfg) s t bodyRun
  have readyQuery : ScoreWords (relabel m.symm (relabel p t)) "candidate_vcat_6" Bool.true :=
    score_at (names := m.symm) (by decide +kernel)
      (score_at (names := p) (by decide +kernel : p.regions "candidate_vcat_7" = "candidate_vcat_7") words.query)
  have readyKey : ScoreWords (relabel m.symm (relabel p t)) "candidate_vcat_7" Bool.false :=
    score_at (names := m.symm) (by decide +kernel)
      (score_at (names := p) (by decide +kernel : p.regions "candidate_vcat_8" = "candidate_vcat_8") words.key)
  exact ⟨relabel p t, run, ⟨
    score_at (names := n.symm) (by decide +kernel) readyQuery,
    score_at (names := n.symm) (by decide +kernel) readyKey,
    phase_memory (by decide +kernel : m.regions "candidate_vbmm_1" = "candidate_vbmm_3")
      (by decide +kernel) (target_memory (names := p) (by decide +kernel) words.values),
    phase_memory (by decide +kernel : m.regions "candidate_vto_copy_6" = "candidate_vto_copy_6")
      (by decide +kernel) (target_memory (names := p) (by decide +kernel) words.output),
    phase_memory (by decide +kernel : m.regions "candidate_vto_copy_21" = "candidate_vto_copy_23")
      (by decide +kernel) (target_memory (names := p) (by decide +kernel) words.norm)⟩⟩

private theorem segment_ends :
    CandidateSegmentSource.slice CandidateSegmentSource.donor 338 392 ++
      CandidateSegmentSource.slice CandidateSegmentSource.donor 730 24 =
    CandidateSegmentSource.slice CandidateSegmentSource.donor 338 416 := rfl

private theorem pack_ends : chunk 311 18 ++ chunk 329 416 = chunk 311 434 := rfl

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (data : CandidateProjected.Result s)
    (qZero : ZeroMemory s "candidate_vadd_5" 65536) (kZero : ZeroMemory s "candidate_vadd_6" 8192)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) bounds (chunk 311 434) s t ∧
      MemoryAs t "candidate_vsum_1" 8192 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vadd_15" 196608 (fun _ => bf plus16) ∧
      MemoryAs t "candidate_vselect_backward" 32768 (fun _ => bf plus16) := by
  let cfg := withBf16Add (segmentConfiguration rest)
  obtain ⟨a, prep, packed⟩ := pack cfg s data qZero kZero
  obtain ⟨b, adjoint, tiles⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateExecution.after_pack rest
    (relabel m.symm a) packed (source_memory (names := m) (by decide +kernel) (keep prep (by decide +kernel) gradient))
  have weights := source_memory (names := m)
    (by decide +kernel : m.regions "candidate_vto_copy_5" = "candidate_vto_copy_5")
    (keep prep (by decide +kernel) data.heads)
  obtain ⟨t, combine, sums, key⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateTail.combine rest b tiles
    (keep adjoint (by decide +kernel) weights)
  have back := CandidateSegmentSource.execute (machine rest) a t
    (pin (adjoint.concat combine) segment_ends)
  have opening : Trace (machine rest) bounds (chunk 311 18) s a := by
    rw [← same_machine rest]
    exact prep
  exact ⟨relabel m t, pin (opening.concat back) pack_ends,
    target_memory (names := m) (by decide +kernel) sums,
    target_memory (names := m) (by decide +kernel) (keep combine (by decide +kernel) tiles.query),
    target_memory (names := m) (by decide +kernel) key⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidatePacking
