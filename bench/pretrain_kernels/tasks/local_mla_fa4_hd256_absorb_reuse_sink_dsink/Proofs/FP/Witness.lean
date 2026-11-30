import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open local_mla_fa4_hd256_absorb_sink_dsink.ReferencePrefix (Inputs)
open WitnessInput (bounds sample)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 21000000

abbrev referenceBackend := local_mla_fa4_hd256_absorb_sink_dsink.ReferenceExecution.arithmetic

abbrev candidateBackend := local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp.backend

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := candidateBackend rest, pids := fun _ => 0 }

private theorem projection_inputs (call : Invocation Word) : Inputs (call.initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem sink_input (call : Invocation Word) :
    MemoryAs (call.initial sample) "parameter7" 8 (fun _ => fp negativeInfinity) := by
  intro i live
  rw [Invocation.initial_mem]
  exact WitnessInput.sink i live

private theorem gradient_input (call : Invocation Word) :
    MemoryAs (call.initial sample) "input1" 131072 (fun _ => bf plus16) := by
  intro i live
  rw [Invocation.initial_mem]
  exact WitnessInput.gradient i live

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧
      ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧
      runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf (FP.Value.qNaN .bf16) ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let proposed := newJob rest
  obtain ⟨left, reference, before⟩ := ReferenceExecution.execute rest (old.initial sample) (projection_inputs old) (sink_input old)
  obtain ⟨right, candidate, after⟩ := CandidateExecution.execute rest (proposed.initial sample)
    (projection_inputs proposed) (sink_input proposed) (gradient_input proposed)
  refine ⟨left, right, ?_, ?_, ?_, ?_, before, after⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    exact candidate.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    exact candidate.ran

#axiomsClean projection_inputs
#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.FPWitness
