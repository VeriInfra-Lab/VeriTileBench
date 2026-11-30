import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferenceFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseCandidateFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_tail)
open SparseUpstream (bounds sample)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 19000000
attribute [local irreducible] Kernels.original Kernels.candidate

abbrev referenceBackend := SparseReferenceBackward.backend

abbrev candidateBackend (rest : Algebra Word) :=
  local_mla_fa4_absorb_dx.CandidateScores.backend (withBf16Add rest)

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := candidateBackend rest, pids := fun _ => 0 }

private theorem parameters (invocation : Invocation Word) :
    SparseCandidateParameters.Inputs (invocation.initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem upstream (invocation : Invocation Word) :
    MemoryAs (invocation.initial sample) "input1" 131072 (fun i => bf (SparseUpstream.upstream i)) := by
  intro i inside
  rw [Invocation.initial_mem]
  exact SparseUpstream.gradient i inside

theorem run_witness (rest : Algebra Word) :
    ∃ reference proposed,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some reference ∧ runSchedule [newJob rest] sample = some proposed ∧
      reference.mem "out" 65536 = bf (FP.Value.ofBits .bf16 0x3f81) ∧
      proposed.mem "out" 65536 = bf (FP.Value.ofBits .bf16 0x4001) := by
  let old := oldJob rest
  let new := newJob rest
  let configured := withBf16Add rest
  obtain ⟨a, readReference, readyReference⟩ := SparseReferenceAttention.execute configured
    (old.initial sample) (parameters old) (upstream old)
  obtain ⟨ref, runReference, lhs⟩ := SparseReferenceFinish.execute rest a readyReference
  obtain ⟨c, readCandidate, readyCandidate⟩ := SparseCandidateAttention.execute configured
    (new.initial sample) (parameters new) (upstream new)
  obtain ⟨cand, runCandidate, rhs⟩ := SparseCandidateFinish.execute configured c readyCandidate
  have actualReference := concatenate_tail (body := Kernels.original.surfaceBody) (offset := 386)
    readReference runReference
  have actualCandidate := concatenate_tail (body := Kernels.candidate.surfaceBody) (offset := 426)
    readCandidate runCandidate
  refine ⟨ref, cand, ?_, ?_, ?_, ?_, lhs, rhs⟩
  · rw [scheduleSafe_singleton]
    exact actualReference.safe
  · rw [scheduleSafe_singleton]
    exact actualCandidate.safe
  · rw [runSchedule_singleton]
    exact actualReference.ran
  · rw [runSchedule_singleton]
    exact actualCandidate.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseWitness
