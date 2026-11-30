import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateRotaryAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateSetup
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.DenseAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.RotaryAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.WriteAdjointRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateDenseAdjointSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.CandidateWriteSource.Execute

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
open local_mla_fa4_absorb_varlen_dx.FullCandidateStem (Saved)

private theorem saved_at {s : State Word} (data : CandidateSetup.Saved s) :
    Saved (relabel CandidateWriteSource.names.symm s) := by
  let n := CandidateWriteSource.names
  exact ⟨source_memory (names := n) rfl data.queryInput,
    source_memory (names := n) rfl data.queryNorm, source_memory (names := n) rfl data.keyInput,
    source_memory (names := n) rfl data.keyNorm, source_memory (names := n) rfl data.queryGain,
    source_memory (names := n) rfl data.keyGain, source_memory (names := n) rfl data.queryWeight,
    source_memory (names := n) rfl data.queryHeads, source_memory (names := n) rfl data.keyWeight⟩

#axiomsClean saved_at

attribute [local irreducible] Kernels.candidate relabel in
private theorem store_adjoints (rest : Algebra Word) (s : State Word) (ready : Rotated s) :
    ∃ t, Trace (machine rest) limits (chunk 1026 180) s t ∧ t.mem "out" 0 = bf plus16 := by
  let M := machine rest
  let write := CandidateWriteSource.names
  have headPort : write.regions "candidate_vadd_18" = "candidate_vadd_19" := by decide +kernel
  have keyPort : write.symm.regions "candidate_vadd_21" = "candidate_vadd_23" := by decide +kernel
  have queryPort : write.symm.regions "candidate_vcat_16" = "candidate_vcat_15" := by decide +kernel
  obtain ⟨t, ran, word⟩ := WriteAdjointRun.execute rest (relabel write.symm s)
    (saved_at ready.saved) (source_memory (names := write) headPort ready.head)
    (local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared.zero_move (p := write.symm) keyPort ready.key)
    (local_mla_fa4_absorb_varlen_wgrad.CandidatePrepared.zero_move (p := write.symm) queryPort ready.query)
  exact ⟨relabel write t, CandidateWriteSource.execute M s t ran, (relabel_mem write t "out" 0).trans word⟩

#axiomsClean store_adjoints

theorem from_adjoints (rest : Algebra Word) (s : State Word) (ready : AdjointInputs s) :
    ∃ t, Trace (machine rest) limits (chunk 932 274) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨a, reduction, data⟩ := reduce_adjoints rest s ready
  obtain ⟨b, rotation, ready⟩ := rotate_adjoints rest a data
  obtain ⟨t, stored, output⟩ := store_adjoints rest b ready
  have tail := stitch 951 75 180 rotation stored
  exact ⟨t, stitch 932 19 255 reduction tail, output⟩

#axiomsClean from_adjoints

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateExecution
