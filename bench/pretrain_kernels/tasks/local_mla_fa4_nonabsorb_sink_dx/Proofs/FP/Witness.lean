import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.FPWitness

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16 tokens)
open local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix (Inputs)
abbrev limits := BufferBounds.bounds

noncomputable section
set_option maxRecDepth 31500
set_option maxHeartbeats 22000000

abbrev referenceBackend := local_mla_fa4_nonabsorb_dx.ReferenceTail.backend
abbrev candidateBackend := local_mla_fa4_te_rope_nonabsorb_dx.RotaryMachine.machine

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := candidateBackend rest, pids := fun _ => 0 }

abbrev state := WitnessInput.sample

private theorem projection_input (call : Invocation Word) : Inputs (call.initial state) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem gradient_input (call : Invocation Word) :
    local_mla_fa4_nonabsorb_sink_dsink.CandidateGradientReadback.Zero16 (call.initial state) "input1" 131072 := by
  intro i inside
  rw [Invocation.initial_mem]
  exact WitnessInput.gradient i inside

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe limits [oldJob rest] state ∧
      ScheduleSafe limits [newJob rest] state ∧
      runSchedule [oldJob rest] state = some left ∧
      runSchedule [newJob rest] state = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let proposed := newJob rest
  obtain ⟨left, reference, before⟩ := ReferenceExecution.execute rest (old.initial state) (projection_input old)
  obtain ⟨right, candidate, after⟩ := CandidateExecution.execute rest (proposed.initial state)
    (projection_input proposed) (gradient_input proposed)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.FPWitness
