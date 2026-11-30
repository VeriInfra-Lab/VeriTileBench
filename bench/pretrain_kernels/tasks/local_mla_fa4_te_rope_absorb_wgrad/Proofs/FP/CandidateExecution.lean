import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightWriteWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightWriteSource.Finish
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_absorb_dx.NumericalModel (model scoreOperand)
open WeightWriteSource (names limits targetBody slice)
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 15000000
private theorem output (rest : Algebra Word) (s : State Word) (data : WeightAdjoints.Ready s) :
    ∃ t, Trace (model rest) limits (slice targetBody 689 27) s t ∧ t.mem "out" 0 = bf plus16 := by
  obtain ⟨t, stored, word⟩ := WeightWriteWords.execute (scoreOperand rest) (relabel names.symm s)
    ⟨source_memory (names := names) (by decide +kernel) data.firstKey,
     source_memory (names := names) (by decide +kernel) data.firstValue⟩
    ⟨source_memory (names := names) (by decide +kernel) data.secondKey,
     source_memory (names := names) (by decide +kernel) data.secondValue⟩
    (source_memory (names := names) (by decide +kernel) data.latent)
  rw [local_mla_fa4_te_rope_absorb_dx.NumericalModel.scores rest] at stored
  exact ⟨_, WeightWriteSource.Finish.transport _ s t stored, (relabel_mem names t "out" 0).trans word⟩

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (model rest) limits targetBody (job.initial WitnessInput.sample) t ∧ t.mem "out" 0 = bf plus16 := by
  let s := job.initial WitnessInput.sample
  have inputs : Inputs s := by constructor <;> (intro i hi; rw [Invocation.initial_mem]; rfl)
  have upstream : local_mla_fa4_te_rope_absorb_dx.ProjectionOperands.InputGradient s := by
    intro i hi
    rw [Invocation.initial_mem]
    exact WitnessInput.gradient i hi
  obtain ⟨a, front, forward⟩ := CandidateForward.execute rest s inputs upstream
  obtain ⟨b, reverse, adjoints⟩ := WeightAdjoints.execute rest a forward
  obtain ⟨t, write, word⟩ := output rest b adjoints
  exact ⟨t, pin (front.concat (reverse.concat write)) (by rfl), word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateExecution
