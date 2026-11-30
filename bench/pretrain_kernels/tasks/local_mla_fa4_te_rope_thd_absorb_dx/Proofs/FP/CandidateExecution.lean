import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSegmentAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateWriteback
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
set_option maxHeartbeats 8000000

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
theorem finish (rest : Algebra Word) (s : State Word) (ready : CandidateSetup.Ready s) :
    ∃ t, Trace (machine rest) limits (chunk 337 869) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, before, live⟩ := run_adjoint_segments rest s ready
  obtain ⟨t, tail, word⟩ := from_adjoints rest a live
  exact ⟨t, stitch 337 595 274 before tail, word⟩

#axiomsClean finish

private theorem complete_layout : body.take 337 ++ chunk 337 869 = body := by
  change body.take 337 ++ (body.drop 337).take 869 = body
  rw [← List.take_add]
  exact List.take_of_length_le (by decide +kernel)

attribute [local irreducible] Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits body s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, pre, ready⟩ := CandidateSetup.execute (withLog (profile rest)) s input gradient
    (literal_key_width rest _)
  obtain ⟨t, tail, word⟩ := finish rest a ready
  exact ⟨t, pin (pre.concat tail) complete_layout, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution
