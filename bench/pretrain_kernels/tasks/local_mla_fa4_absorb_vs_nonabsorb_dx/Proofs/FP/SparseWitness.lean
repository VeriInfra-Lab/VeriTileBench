import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateFinish
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16)
open SparseInput (sample bounds)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000
attribute [local irreducible] Kernels.original Kernels.candidate

abbrev backend := SparseReferenceFinish.backend

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := backend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := backend rest, pids := fun _ => 0 }

private theorem upstream (job : Invocation Word) :
    MemoryAs (job.initial sample) "input1" 131072 (fun i => bf (SparseOverflowWords.upstream i)) := by
  intro i hi
  rw [Invocation.initial_mem]
  exact SparseInput.gradient i hi

theorem run_witness (rest : Algebra Word) :
    ∃ a b, ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some a ∧ runSchedule [newJob rest] sample = some b ∧
      a.mem "out" 0 = bf plus16 ∧ b.mem "out" 0 = bf nan16 := by
  let old := oldJob rest
  let new := newJob rest
  obtain ⟨a, reference, finite⟩ := SparseReferenceFinish.original rest (old.initial sample)
    (SparseInput.front _ (Invocation.initial_mem _ _)) (upstream old)
  obtain ⟨b, proposed, overflow⟩ := SparseCandidateFinish.candidate rest (new.initial sample)
    (SparseInput.front _ (Invocation.initial_mem _ _)) (upstream new)
  refine ⟨a, b, ?_, ?_, ?_, ?_, finite, overflow⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    exact proposed.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    exact proposed.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseWitness
