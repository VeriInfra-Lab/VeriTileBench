import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open WitnessInput (bounds sample)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

abbrev arithmetic (rest : Algebra Word) := backend (withKeyWidth rest)

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := arithmetic rest, pids := fun _ => 0 }

private theorem inputs (rest : Algebra Word) : CandidateProjection.Inputs ((oldJob rest).initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧
      ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧
      runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest).initial sample
  have same : (newJob rest).initial sample = s := rfl
  obtain ⟨left, reference, referenceWord⟩ := ReferenceOutput.execute rest s (inputs rest)
  obtain ⟨right, proposed, proposedWord⟩ := CandidateExecution.execute rest s (inputs rest)
  refine ⟨left, right, ?_, ?_, ?_, ?_, referenceWord, proposedWord⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds SourceLayout.candidate ((newJob rest).initial sample)
    rw [same]
    exact proposed.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    change run (arithmetic rest) SourceLayout.candidate ((newJob rest).initial sample) = some right
    rw [same]
    exact proposed.ran

#axiomsClean inputs
#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.FPWitness

