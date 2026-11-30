import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateInputSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.CandidateProjectionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.CandidateSaved
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.CandidateHeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjected

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp sixteen16 sixteen32 inverse16 initialLatent headLane one16 queryWord keyWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 18500000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev h := CandidateInputSource.names
private abbrev p := CandidateProjectionSource.names

structure Saved (s : State Word) : Prop where
  qInput : MemoryAs s "candidate_vto_copy_20" 32768 (fun _ => fp sixteen32)
  qNorm : MemoryAs s "candidate_vrsqrt" 128 (fun _ => fp inverse16)
  kInput : MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => fp sixteen32)
  kNorm : MemoryAs s "candidate_vrsqrt_1" 128 (fun _ => fp inverse16)
  qGain : MemoryAs s "candidate_vto_copy_1" 256 (fun _ => bf one16)
  kGain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)
  qWeight : MemoryAs s "candidate_vto_copy" 131072 (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  qHeads : MemoryAs s "candidate_vto_copy_2" 393216
    (fun i => bf (if i / 256 % 192 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  kWeight : MemoryAs s "candidate_vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))

structure Result (s : State Word) : Prop where
  query : MemoryAs s "candidate_vmm_1" 196608 (fun i => bf (headLane Bool.true (decide (i % 192 = 0))))
  key : MemoryAs s "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256))))
  norm : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16)
  heads : MemoryAs s "candidate_vto_copy_5" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  output : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)
  saved : Saved s

def savedRegions : List RegionName :=
  ["candidate_vto_copy_20", "candidate_vrsqrt", "candidate_vto_copy_22", "candidate_vrsqrt_1",
    "candidate_vto_copy_1", "candidate_vto_copy_4", "candidate_vto_copy", "candidate_vto_copy_2",
    "candidate_vto_copy_3"]

theorem keep_saved {M : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace M limits code s t)
    (allowed : savedRegions.all (fun r => code.all (avoids r)) = Bool.true) (fields : Saved s) : Saved t := by
  have read {r : RegionName} {size : Nat} {words : Nat → Cell Word}
      (seen : r ∈ savedRegions) (before : MemoryAs s r size words) : MemoryAs t r size words :=
    keep ran (List.all_eq_true.mp allowed r seen) before
  exact ⟨read (by decide) fields.qInput, read (by decide) fields.qNorm,
    read (by decide) fields.kInput, read (by decide) fields.kNorm,
    read (by decide) fields.qGain, read (by decide) fields.kGain, read (by decide) fields.qWeight,
    read (by decide) fields.qHeads, read (by decide) fields.kWeight⟩

private theorem from_fwd_layout :
    local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.slice
      local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.donor 144 57 ++
    local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.slice
      local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.donor 201 49 =
    local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.slice
      local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.donor 144 106 := rfl

private theorem transfer_bounds (M : Algebra Word) :
    Transfers M local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds CandidateProjectionSource.former
      (CandidateProjectionSource.slice CandidateProjectionSource.donor 144 106) := by
  change Transfers M local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.former
    (sourceBounds local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.names
      local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.limits)
    (local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.slice
      local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.donor 144 106)
  rw [← from_fwd_layout]
  exact append (local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.Part4.bounded M)
    (local_mla_fa4_nonabsorb_varlen_dx.CandidateStemSource.Part5.bounded M)

attribute [local irreducible] Kernels.candidate relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (body.take 186) s t ∧ Result t := by
  let M := backend rest
  have ready : Inputs (relabel h.symm s) :=
    ⟨source_memory (names := h) (by decide +kernel) input.input,
      source_memory (names := h) (by decide +kernel) input.queryProjection,
      source_memory (names := h) (by decide +kernel) input.queryGain,
      source_memory (names := h) (by decide +kernel) input.queryHeads,
      source_memory (names := h) (by decide +kernel) input.keyProjection,
      source_memory (names := h) (by decide +kernel) input.keyGain,
      source_memory (names := h) (by decide +kernel) input.keyHeads,
      source_memory (names := h) (by decide +kernel) input.outputWeight⟩
  obtain ⟨a, start, data⟩ := local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved.cast_inputs rest (relabel h.symm s) ready
  have cast := CandidateInputSource.execute M s a start
  have move {r : RegionName} {size : Nat} {words : Nat → Cell Word}
      (old : h.regions r = r) (new : p.regions r = r) (word : MemoryAs a r size words) :
      MemoryAs (relabel p.symm (relabel h a)) r size words :=
    source_memory (names := p) new (target_memory (names := h) old word)
  have projected : Prepared "candidate_" (relabel p.symm (relabel h a)) :=
    ⟨move (by decide +kernel) (by decide +kernel) data.input,
      move (by decide +kernel) (by decide +kernel) data.queryProjection,
      move (by decide +kernel) (by decide +kernel) data.queryGain,
      move (by decide +kernel) (by decide +kernel) data.queryHeads,
      move (by decide +kernel) (by decide +kernel) data.keyProjection,
      move (by decide +kernel) (by decide +kernel) data.keyGain,
      move (by decide +kernel) (by decide +kernel) data.keyHeads,
      move (by decide +kernel) (by decide +kernel) data.outputWeight⟩
  obtain ⟨t, donor, output⟩ :=
    local_mla_fa4_nonabsorb_varlen_wgrad.CandidateHeadWords.project rest _ projected
  have old : Trace M CandidateProjectionSource.former
      (CandidateProjectionSource.slice CandidateProjectionSource.donor 144 106) (relabel p.symm (relabel h a)) t :=
    ⟨donor.ran, trace M _ _ _ (transfer_bounds M) _ donor.safe⟩
  have saved := local_mla_fa4_nonabsorb_varlen_dx.CandidateSaved.after_geometry rest
    (relabel p.symm (relabel h a)) t projected old output.rawKey
  have bound := CandidateProjectionSource.execute M (relabel h a) t old
  exact ⟨relabel p t, concatenate_prefix (body := body) (offset := 80) (count := 106) cast bound,
    ⟨target_memory (names := p) (by decide +kernel) output.query,
      target_memory (names := p) (by decide +kernel) output.rawKey,
      target_memory (names := p) (by decide +kernel) output.normalized,
      target_memory (names := p) (by decide +kernel) output.headWeights,
      target_memory (names := p) (by decide +kernel) output.outputWeights,
      ⟨target_memory (names := p) (by decide +kernel) saved.qInput,
        target_memory (names := p) (by decide +kernel) saved.qNorm,
        target_memory (names := p) (by decide +kernel) saved.kInput,
        target_memory (names := p) (by decide +kernel) saved.kNorm,
        target_memory (names := p) (by decide +kernel) saved.qGain,
        target_memory (names := p) (by decide +kernel) saved.kGain,
        target_memory (names := p) (by decide +kernel) saved.qWeight,
        target_memory (names := p) (by decide +kernel) saved.qHeads,
        target_memory (names := p) (by decide +kernel) saved.kWeight⟩⟩⟩

#axiomsClean keep_saved
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateProjected
