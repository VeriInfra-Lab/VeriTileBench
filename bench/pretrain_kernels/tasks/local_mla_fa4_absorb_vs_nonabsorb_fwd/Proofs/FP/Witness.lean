import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.CandidateBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.WitnessCandidateExecution
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (model witnessRest bf nan16)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open ProjectionInputs (Inputs)
open VeriTile.Triton.FP.NonAbsorbWideScore (linear_cell)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

abbrev arithmetic (rest : Algebra Word) := model (witnessRest (withKeyWidth rest))

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := arithmetic rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := arithmetic rest, pids := fun _ => 0 }

private theorem sample_inputs (rest : Algebra Word) :
    Inputs ((oldJob rest).initial sample) := by
  constructor
  all_goals intro i fit
  all_goals rw [Invocation.initial_mem]
  · have observed := typed ⟨0,by decide⟩ ((⟨i,fit⟩ : Fin 131072),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [131072] ((⟨i,fit⟩ : Fin 131072),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨1,by decide⟩ ((⟨i,fit⟩ : Fin 256),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [256] ((⟨i,fit⟩ : Fin 256),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨2,by decide⟩ ((⟨i,fit⟩ : Fin 393216),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [393216] ((⟨i,fit⟩ : Fin 393216),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨3,by decide⟩ ((⟨i,fit⟩ : Fin 294912),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [294912] ((⟨i,fit⟩ : Fin 294912),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨4,by decide⟩ ((⟨i,fit⟩ : Fin 512),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [512] ((⟨i,fit⟩ : Fin 512),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨5,by decide⟩ ((⟨i,fit⟩ : Fin 1048576),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [1048576] ((⟨i,fit⟩ : Fin 1048576),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨6,by decide⟩ ((⟨i,fit⟩ : Fin 524288),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [524288] ((⟨i,fit⟩ : Fin 524288),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed
  · have observed := typed ⟨7,by decide⟩ ((⟨i,fit⟩ : Fin 131072),PUnit.unit) trivial
    change sample.mem _ (TileShape.linearIndex [131072] ((⟨i,fit⟩ : Fin 131072),PUnit.unit)) = _ at observed
    rwa [linear_cell] at observed


theorem run_witness (rest : Algebra Word) :
    ∃ left right,
      ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some left ∧ runSchedule [newJob rest] sample = some right ∧
      left.mem "out" 0 = bf nan16 ∧ right.mem "out" 0 = bf plus16 := by
  let s := (oldJob rest).initial sample
  have same : (newJob rest).initial sample = s := rfl
  obtain ⟨left, reference, referenceWord⟩ := WitnessReferenceExecution.execute rest s (sample_inputs rest)
  obtain ⟨right, proposed, proposedWord⟩ := WitnessCandidateExecution.execute rest s (sample_inputs rest)
  refine ⟨left,right,?_,?_,?_,?_,referenceWord,proposedWord⟩
  · simpa only [scheduleSafe_singleton, Invocation.Safe, TraceSafe, oldJob] using reference.safe
  · rw [scheduleSafe_singleton]
    change Safety.traceSafeList (arithmetic rest) bounds Kernels.candidate.surfaceBody ((newJob rest).initial sample)
    rw [same]
    exact CandidateBounds.safe _ _ (FPWitness.candidate_source ▸ proposed.safe)
  · simpa only [runSchedule_singleton, Invocation.run, FP.Structural.exec, oldJob] using reference.ran
  · rw [runSchedule_singleton]
    change run (arithmetic rest) Kernels.candidate.surfaceBody ((newJob rest).initial sample) = some right
    rw [same]
    exact FPWitness.candidate_source ▸ proposed.ran

#axiomsClean run_witness

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.FPWitness
