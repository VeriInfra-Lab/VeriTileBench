import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FPWitness

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open ReferenceSource (limits)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 22000000

abbrev referenceBackend := ReferenceSource.machine
abbrev candidateBackend := ProjectionSource.machine

def oldJob (reuse : Bool) (rest : Algebra Word) : Invocation Word :=
  { kernel := if reuse then local_mla_fa4_te_rope_cp_absorb_reuse_fwd.Kernels.original else Kernels.original
    backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (reuse : Bool) (rest : Algebra Word) : Invocation Word :=
  { kernel := if reuse then local_mla_fa4_te_rope_cp_absorb_reuse_fwd.Kernels.candidate else Kernels.candidate
    backend := candidateBackend rest, pids := fun _ => 0 }

abbrev state := WitnessInput.sample

private theorem projection_input (call : Invocation Word) : Inputs (call.initial state) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem reference_input (call : Invocation Word) :
    Inputs (relabel ReferenceSource.names.symm (call.initial state)) := by
  constructor <;> (intro i _; unfold relabel; dsimp only; rw [Invocation.initial_mem]; rfl)

private theorem rank_input (call : Invocation Word) : RankLoop.inputWords (call.initial state) := by
  intro i
  rw [Invocation.initial_mem]
  rfl

theorem run_witness (rest : Algebra Word) (reuse : Bool) :
    ∃ left right,
      ScheduleSafe (limits reuse) [oldJob reuse rest] state ∧
      ScheduleSafe (limits reuse) [newJob reuse rest] state ∧
      runSchedule [oldJob reuse rest] state = some left ∧
      runSchedule [newJob reuse rest] state = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob reuse rest
  let proposed := newJob reuse rest
  obtain ⟨left, reference, before⟩ := ReferenceSource.execute rest reuse (old.initial state) (reference_input old)
  obtain ⟨right, candidate, after⟩ := CandidateExecution.execute rest reuse (proposed.initial state)
    (projection_input proposed) (rank_input proposed)
  refine ⟨left, right, ?_, ?_, ?_, ?_, before, after⟩
  · rw [scheduleSafe_singleton]
    cases reuse <;> exact reference.safe
  · rw [scheduleSafe_singleton]
    cases reuse <;> exact candidate.safe
  · rw [runSchedule_singleton]
    cases reuse <;> exact reference.ran
  · rw [runSchedule_singleton]
    cases reuse <;> exact candidate.ran

#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.FPWitness
