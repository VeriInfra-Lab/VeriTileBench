import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ReferenceSource.Execute

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FPWitness

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16 tokens)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
private abbrev limits := ReferenceSource.limits

noncomputable section
set_option maxRecDepth 31500
set_option maxHeartbeats 22000000

abbrev referenceBackend := ReferenceSource.machine
abbrev candidateBackend := ProjectionSource.machine

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := candidateBackend rest, pids := fun _ => 0 }

abbrev state := WitnessInput.sample

private theorem projection_input (call : Invocation Word) : Inputs (call.initial state) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem reference_input (call : Invocation Word) :
    Inputs (relabel local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource.names.symm (call.initial state)) := by
  constructor <;> (intro i _; unfold relabel; dsimp only; rw [Invocation.initial_mem]; rfl)

private theorem rank_input (call : Invocation Word) : local_mla_fa4_te_rope_cp_absorb_fwd.RankLoop.inputWords (call.initial state) := by
  intro i
  rw [Invocation.initial_mem]
  rfl

private theorem unused_reorder_tail (call : Invocation Word) (i : Nat) (_ : 65536 ≤ i) :
    (call.initial state).mem local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder.target i = bf (tokens i) := by
  rw [Invocation.initial_mem]
  rfl

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe limits [oldJob rest] state ∧
      ScheduleSafe limits [newJob rest] state ∧
      runSchedule [oldJob rest] state = some left ∧
      runSchedule [newJob rest] state = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let proposed := newJob rest
  obtain ⟨left, reference, before⟩ := ReferenceSource.execute rest (old.initial state) (reference_input old)
  obtain ⟨right, candidate, after⟩ := CandidateExecution.execute rest (proposed.initial state)
    (projection_input proposed) (rank_input proposed) (unused_reorder_tail proposed)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.FPWitness
