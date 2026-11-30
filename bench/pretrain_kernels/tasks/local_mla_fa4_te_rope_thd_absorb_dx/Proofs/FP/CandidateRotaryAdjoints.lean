import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateDenseReduction
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.DenseAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateDenseAdjointSource.Slice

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
set_option maxHeartbeats 2200000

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
open local_mla_fa4_absorb_varlen_dx.AdjointModel (profile literal_key_width)

structure Rotated (s : State Word) : Prop where
  head : MemoryAs s "candidate_vadd_19" 65536 (fun _ => bf plus16)
  key : ZeroMemory s "candidate_vadd_21" 8192
  query : ZeroMemory s "candidate_vcat_16" 196608
  saved : CandidateSetup.Saved s

attribute [local irreducible] Kernels.candidate in
theorem rotate_adjoints (rest : Algebra Word) (s : State Word) (ready : Reduced s) :
    ∃ t, Trace (machine rest) limits (chunk 951 75) s t ∧ Rotated t := by
  obtain ⟨c, angles, key, query⟩ := RotaryAdjointRun.execute rest s ready.keySum ready.query ready.rotary
  have head := keep angles (by decide +kernel) ready.head
  have saved := CandidateSetup.keep_saved angles ready.saved (by decide +kernel)
  exact ⟨c, angles, ⟨head, key, query, saved⟩⟩

#axiomsClean rotate_adjoints

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution
