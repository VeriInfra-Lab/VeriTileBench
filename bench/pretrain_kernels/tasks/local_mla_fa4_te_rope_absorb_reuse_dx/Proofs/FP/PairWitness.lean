import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.CandidateExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_reuse_dx.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PairWitness

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16)
open WitnessInput (sample bounds)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 5000000
attribute [local irreducible] Kernels.original Kernels.candidate

abbrev backend := local_mla_fa4_te_rope_absorb_dx.NumericalModel.model
private abbrev referenceRest (rest : Algebra Word) :=
  local_mla_fa4_hd256_absorb_dx.GradientModel.withLiterals (local_mla_fa4_absorb_sink_dsink.CandidateLogWord.withLog rest)

private theorem common (rest : Algebra Word) : local_mla_fa4_te_rope_absorb_dx.ReferenceExecution.backend (referenceRest rest) = backend rest := local_mla_fa4_te_rope_absorb_dx.NumericalModel.reference rest

def oldJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.original, backend := backend rest, pids := fun _ => 0 }

def newJob (rest : Algebra Word) : Invocation Word :=
  { kernel := Kernels.candidate, backend := backend rest, pids := fun _ => 0 }

theorem run_witness (rest : Algebra Word) :
    ∃ a b, ScheduleSafe bounds [oldJob rest] sample ∧ ScheduleSafe bounds [newJob rest] sample ∧
      runSchedule [oldJob rest] sample = some a ∧ runSchedule [newJob rest] sample = some b ∧
      a.mem "out" 0 = bf nan16 ∧ b.mem "out" 0 = bf plus16 := by
  let old := oldJob rest
  let new := newJob rest
  obtain ⟨a, oldTrace, overflow⟩ := ReferenceExecution.execute (referenceRest rest) old
  have reference : FP.StableTopKScratch.Trace (backend rest) bounds Kernels.original.surfaceBody (old.initial sample) a :=
    Eq.mp (congrArg (fun M => FP.StableTopKScratch.Trace M bounds Kernels.original.surfaceBody (old.initial sample) a) (common rest)) oldTrace
  obtain ⟨b, proposed, finite⟩ := CandidateExecution.execute rest new
  refine ⟨a, b, ?_, ?_, ?_, ?_, overflow, finite⟩
  · rw [scheduleSafe_singleton]
    exact reference.safe
  · rw [scheduleSafe_singleton]
    exact proposed.safe
  · rw [runSchedule_singleton]
    exact reference.ran
  · rw [runSchedule_singleton]
    exact proposed.ran

#axiomsClean run_witness
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_reuse_dx.PairWitness
