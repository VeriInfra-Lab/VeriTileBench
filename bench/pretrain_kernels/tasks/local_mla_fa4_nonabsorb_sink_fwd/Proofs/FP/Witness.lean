import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessCandidate

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput (sample bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := SinkPreparation.model rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := SinkPreparation.model rest, pids := fun _ => 0 }

private theorem sample_inputs (rest : Algebra Word) :
    ProjectionPrefix.Inputs ((oldJob rest).initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧ runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest).initial sample
  have same : (newJob rest).initial sample = s := rfl
  obtain ⟨left,reference,referenceWord⟩ := WitnessOriginal.execute rest s (sample_inputs rest)
  obtain ⟨right,proposed,proposedWord⟩ := WitnessCandidate.execute rest s (sample_inputs rest)
  refine ⟨left,right,?_,?_,?_,?_,referenceWord,proposedWord⟩
  · simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, oldJob] using reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (SinkPreparation.model rest) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [same]
    exact proposed.safe
  · simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, oldJob] using reference.ran
  · rw [runSchedule_singleton]
    change run (SinkPreparation.model rest) Kernels.candidate.surfaceBody ((newJob rest).initial sample) = some right
    rw [same]
    exact proposed.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.FPWitness
