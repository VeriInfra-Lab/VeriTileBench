import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.CompleteCandidate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open WitnessInput (bounds sample)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

abbrev sharedBackend (rest : Algebra Word) := local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceProbabilities.machine (withBf16Add rest)

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := sharedBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := sharedBackend rest, pids := fun _ => 0 }

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧
      ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧
      runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf (FP.Value.qNaN .bf16) ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let proposed := newJob rest
  obtain ⟨left, reference, before⟩ := ReferenceExecution.execute (withBf16Add rest) old
  obtain ⟨right, candidate, after⟩ := CompleteCandidate.execute rest proposed
  refine ⟨left, right, ?_, ?_, ?_, ?_, before, after⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    exact candidate.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    exact candidate.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.FPWitness
