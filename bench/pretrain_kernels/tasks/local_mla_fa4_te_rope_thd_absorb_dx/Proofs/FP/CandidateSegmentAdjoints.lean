import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.CandidateForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateDenseReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.SegmentAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateAdjointSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_absorb_varlen_dx.FullCandidateRotation (zero_keep finite_keep)
open local_mla_fa4_absorb_varlen_dx.FiniteAngleCast (FiniteMemory)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (machine)

noncomputable section
set_option maxRecDepth 41000
set_option maxHeartbeats 2000000

private abbrev body := Kernels.candidate.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev chunk (offset count : Nat) := (body.drop offset).take count

private theorem stitch {M : Algebra Word} {s a t : State Word} (offset first last : Nat)
    (beginning : Trace M limits (chunk offset first) s a)
    (ending : Trace M limits (chunk (offset + first) last) a t) :
    Trace M limits (chunk offset (first + last)) s t := by
  apply pin (beginning.concat ending)
  simp only [chunk, ← List.drop_drop, ← List.take_add]

open VeriTile.Triton.FP.PermutePair (store32)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_varlen_wgrad.CandidateForward (move_score)
open local_mla_fa4_absorb_varlen_dx.AdjointModel (profile literal_key_width)
open local_mla_fa4_absorb_varlen_dx.FullCandidateStem (Saved)

attribute [local irreducible] Kernels.candidate relabel in
theorem run_adjoint_segments (rest : Algebra Word) (s : State Word) (ready : CandidateSetup.Ready s) :
    ∃ t, Trace (machine rest) limits (chunk 337 595) s t ∧ AdjointInputs t := by
  let M := machine rest
  let scale := CandidateAdjointSource.names
  have qPort : scale.symm.regions "candidate_vcat_8" = "candidate_vcat_7" := by decide +kernel
  have kPort : scale.symm.regions "candidate_vcat_9" = "candidate_vcat_8" := by decide +kernel
  have vPort : scale.regions "candidate_vbmm_6" = "candidate_vbmm_8" := by decide +kernel
  have uPort : scale.regions "candidate_vmm_10" = "candidate_vmm_10" := by decide +kernel
  obtain ⟨a, segments, joined⟩ := SegmentAdjoints.execute (profile rest) (relabel scale.symm s)
    (move_score (p := scale.symm) qPort ready.query) (move_score (p := scale.symm) kPort ready.key)
    (source_memory (names := scale) vPort ready.values) (source_memory (names := scale) uPort ready.upstream)
  have segmented := CandidateAdjointSource.execute M s a segments
  have joinedQ : scale.regions "candidate_vcat_11" = "candidate_vcat_12" := by decide +kernel
  have joinedK : scale.regions "candidate_vcat_12" = "candidate_vcat_13" := by decide +kernel
  have joinedV : scale.regions "candidate_vcat_13" = "candidate_vcat_14" := by decide +kernel
  let a' := relabel scale a
  have live : AdjointInputs a' :=
    ⟨target_memory (names := scale) joinedQ joined.query,
      target_memory (names := scale) joinedK joined.key,
      target_memory (names := scale) joinedV joined.value,
      keep segmented (by decide +kernel) ready.keyHeads,
      CandidateSetup.keep_saved segmented ready.saved (by decide +kernel),
      RotaryAdjointRun.keep_coefficients segmented ready.rotary (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  exact ⟨a', segmented, live⟩

#axiomsClean run_adjoint_segments

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution
