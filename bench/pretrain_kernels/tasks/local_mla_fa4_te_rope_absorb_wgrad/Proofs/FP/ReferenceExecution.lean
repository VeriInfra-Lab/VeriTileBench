import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WeightOutputWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.ReferenceOutputSource.Gradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceExecution
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceOutputSource (names slice donorBody)
noncomputable section
set_option maxRecDepth 34000
abbrev backend := ReferenceProjected.backend

theorem execute (rest : Algebra Word) (job : Invocation Word) :
    ∃ t, Trace (backend rest) WitnessInput.bounds Kernels.original.surfaceBody (job.initial WitnessInput.sample) t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, forward, probability⟩ := ReferenceAttention.execute rest job
  have input : (relabel names.symm a).mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem names.symm a "vsoftmax" 0).trans probability
  obtain ⟨t, reverse, word⟩ := WeightOutputWords.execute (local_mla_fa4_te_rope_nonabsorb_wgrad.Models.referenceDonor rest)
    (relabel names.symm a) input
  rw [local_mla_fa4_te_rope_nonabsorb_wgrad.Models.reference_donor rest] at reverse
  have width : donorBody.drop 313 = slice donorBody 313 67 := rfl
  have actual := ReferenceOutputSource.Gradient.transport (backend rest) a t (pin reverse width)
  exact ⟨_, pin (forward.concat actual) (by rfl), (relabel_mem names t "out" 0).trans word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.ReferenceExecution
