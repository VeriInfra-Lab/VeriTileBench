import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ReferenceRun
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CandidateExecution
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf nan16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open WitnessInput (sample bounds)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

abbrev arithmetic (rest : Algebra Word) := EpilogueWords.backend rest

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := arithmetic rest, pids := fun _ => 0 }

private theorem sample_inputs (rest : Algebra Word) :
    ProjectionPrelude.Inputs ((oldJob rest).initial sample) := by
  constructor <;> (intro i _; rw [Invocation.initial_mem]; rfl)

private theorem sample_sink (rest : Algebra Word) :
    MemoryAs ((oldJob rest).initial sample) "parameter7" 8 (fun _ => fp negativeInfinity) := by
  intro i _
  rw [Invocation.initial_mem]
  rfl

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧ runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest).initial sample
  have same : (newJob rest).initial sample = s := rfl
  obtain ⟨left, reference, referenceWord⟩ := ReferenceRun.execute rest s (sample_inputs rest) (sample_sink rest)
  obtain ⟨right, proposed, proposedWord⟩ := CandidateExecution.execute rest s (sample_inputs rest) (sample_sink rest)
  refine ⟨left,right,?_,?_,?_,?_,referenceWord,proposedWord⟩
  · simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, oldJob] using reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [same]
    exact proposed.safe
  · simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, oldJob] using reference.ran
  · rw [runSchedule_singleton]
    change run (arithmetic rest) Kernels.candidate.surfaceBody ((newJob rest).initial sample) = some right
    rw [same]
    exact proposed.ran

#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.FPWitness
