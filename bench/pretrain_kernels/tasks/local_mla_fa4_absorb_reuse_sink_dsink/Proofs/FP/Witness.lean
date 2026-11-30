import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_sink_dsink.Proofs.FP.CandidateExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open WitnessInput (bounds sample)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

abbrev referenceBackend := ReferenceExecution.backend
abbrev candidateBackend :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.CandidateLogSumExp.backend

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := referenceBackend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := candidateBackend rest, pids := fun _ => 0 }

private theorem input_mem (call : Invocation Word) {region : RegionName} {size : Nat}
    {words : Nat → Cell Word} (known : MemoryAs sample region size words) :
    MemoryAs (call.initial sample) region size words := by
  intro i live
  rw [Invocation.initial_mem]
  exact known i live

private theorem projection_inputs (call : Invocation Word) : Inputs (call.initial sample) :=
  let p := VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.projection_inputs
  ⟨input_mem call p.wq, input_mem call p.gq, input_mem call p.projQ, input_mem call p.wk,
    input_mem call p.gk, input_mem call p.projK, input_mem call p.wo, input_mem call p.tokens⟩

theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧
      ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧
      runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf (FP.Value.qNaN .bf16) ∧ right.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let proposed := newJob rest
  obtain ⟨left, reference, before⟩ := ReferenceExecution.execute rest (old.initial sample)
    (projection_inputs old) (input_mem old VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.sink)
  obtain ⟨right, candidate, after⟩ := CandidateExecution.execute rest (proposed.initial sample)
    (projection_inputs proposed) (input_mem proposed VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.sink)
    (input_mem proposed VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.WitnessInput.gradient)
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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_sink_dsink.FPWitness
