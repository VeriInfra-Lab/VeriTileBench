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
set_option maxHeartbeats 2400000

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

structure AdjointInputs (s : State Word) : Prop where
  query : MemoryAs s "candidate_vcat_12" 196608 (fun _ => bf plus16)
  key : MemoryAs s "candidate_vcat_13" 196608 (fun _ => bf plus16)
  value : MemoryAs s "candidate_vcat_14" 131072 (fun _ => bf plus16)
  keyHeads : local_mla_fa4_absorb_varlen_dx.AdjointMatrix.HeadKeys.Coefficients s
  saved : CandidateSetup.Saved s
  rotary : RotaryCoefficients.FiniteCoefficients s

structure Reduced (s : State Word) : Prop where
  keySum : MemoryAs s "candidate_vsum_4" 8192 (fun _ => bf plus16)
  head : MemoryAs s "candidate_vadd_19" 65536 (fun _ => bf plus16)
  query : MemoryAs s "candidate_vcat_12" 196608 (fun _ => bf plus16)
  saved : CandidateSetup.Saved s
  rotary : RotaryCoefficients.FiniteCoefficients s

attribute [local irreducible] Kernels.candidate relabel in
theorem reduce_adjoints (rest : Algebra Word) (s : State Word) (ready : AdjointInputs s) :
    ∃ t, Trace (machine rest) limits (chunk 932 19) s t ∧ Reduced t := by
  let M := machine rest
  let dense := CandidateDenseAdjointSource.names
  obtain ⟨b, sum, keySum, head⟩ := DenseAdjointRun.execute rest (relabel dense.symm s)
    (source_memory (names := dense) rfl ready.key)
    (source_memory (names := dense) rfl ready.value)
    (source_memory (names := dense) rfl ready.keyHeads)
  have reduced := CandidateDenseAdjointSource.Slice.execute M s b sum
  exact ⟨relabel dense b, reduced, ⟨target_memory (names := dense) rfl keySum,
    target_memory (names := dense) rfl head, keep reduced (by decide +kernel) ready.query,
    CandidateSetup.keep_saved reduced ready.saved (by decide +kernel),
    RotaryAdjointRun.keep_coefficients reduced ready.rotary
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩⟩

#axiomsClean reduce_adjoints


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution
