import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.WitnessInput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16 MemoryAs)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open WitnessInput (sample bounds)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 24000000

abbrev arithmetic := local_mla_fa4_absorb_varlen_dx.AdjointModel.machine

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := arithmetic rest, pids := fun _ => 0 }

private theorem sample_inputs (rest : Algebra Word) :
    Inputs ((oldJob rest).initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem upstream (rest : Algebra Word) :
    MemoryAs ((oldJob rest).initial sample) "input1" 65536 (fun _ => bf plus16) := by
  intro i hi
  rw [Invocation.initial_mem]
  exact WitnessInput.gradient i hi

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧
      ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧
      runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest).initial sample
  have same : (newJob rest).initial sample = s := rfl
  obtain ⟨left, reference, referenceWord⟩ :=
    ReferenceExecution.execute (withLog (local_mla_fa4_absorb_varlen_dx.AdjointModel.profile rest)) s (sample_inputs rest)
      (by intro p _ ax keep values; rfl) (local_mla_fa4_absorb_varlen_dx.AdjointModel.literal_key_width rest _)
  obtain ⟨right, candidateTrace, candidateWord⟩ := CandidateExecution.execute rest s
    (sample_inputs rest) (upstream rest)
  refine ⟨left, right, ?_, ?_, ?_, ?_, referenceWord, candidateWord⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [same]
    exact candidateTrace.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    change run (arithmetic rest) Kernels.candidate.surfaceBody ((newJob rest).initial sample) = some right
    rw [same]
    exact candidateTrace.ran

#axiomsClean sample_inputs
#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.FPWitness
