import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open ProjectionRun (Inputs)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open WitnessInput (sample bounds)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

abbrev arithmetic (rest : Algebra Word) := TrigonometricProfile.backend rest

def oldKernel (shifted : Bool) : ComputeKernel :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Kernels.original else Kernels.original

def newKernel (shifted : Bool) : ComputeKernel :=
  if shifted then VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_nonabsorb_fwd.Kernels.candidate else Kernels.candidate

def oldJob (rest : Algebra Word) (shifted : Bool) : Invocation Word :=
  { kernel := oldKernel shifted, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) (shifted : Bool) : Invocation Word :=
  { kernel := newKernel shifted, backend := arithmetic rest, pids := fun _ => 0 }

private theorem old_surface (shifted : Bool) :
    (oldKernel shifted).surfaceBody = SourceLayout.referenceBody shifted := by
  cases shifted <;> rfl

private theorem new_surface (shifted : Bool) :
    (newKernel shifted).surfaceBody = SourceLayout.candidateBody shifted := by
  cases shifted <;> rfl

private theorem sample_inputs (rest : Algebra Word) (shifted : Bool) :
    Inputs ((oldJob rest shifted).initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

theorem run_witness (rest : Algebra Word) (shifted : Bool) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest shifted] sample ∧
      ScheduleSafe bounds [newJob rest shifted] sample ∧
      runSchedule [oldJob rest shifted] sample = some left ∧
      runSchedule [newJob rest shifted] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest shifted).initial sample
  have same : (newJob rest shifted).initial sample = s := by cases shifted <;> rfl
  obtain ⟨left, reference, referenceWord⟩ := ReferenceExecution.execute
    rest shifted s (sample_inputs rest shifted)
  obtain ⟨right, proposed, proposedWord⟩ := CandidateExecution.execute
    rest shifted s (sample_inputs rest shifted)
  refine ⟨left, right, ?_, ?_, ?_, ?_, referenceWord, proposedWord⟩
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds (oldKernel shifted).surfaceBody s
    rw [old_surface]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds (newKernel shifted).surfaceBody
      ((newJob rest shifted).initial sample)
    rw [same, new_surface]
    exact proposed.safe
  · rw [runSchedule_singleton]
    change run (arithmetic rest) (oldKernel shifted).surfaceBody s = some left
    rw [old_surface]
    exact reference.ran
  · rw [runSchedule_singleton]
    change run (arithmetic rest) (newKernel shifted).surfaceBody
      ((newJob rest shifted).initial sample) = some right
    rw [same, new_surface]
    exact proposed.ran

#axiomsClean old_surface
#axiomsClean new_surface
#axiomsClean sample_inputs
#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.FPWitness
