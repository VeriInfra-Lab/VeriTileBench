import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.ReusedReferenceSource.Part5

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReusedReferenceSource (donor target slice former limits names)

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 13000000

private theorem donorLayout :
    slice donor 0 80 ++ (slice donor 80 100 ++ (slice donor 180 100 ++ (slice donor 280 100 ++ slice donor 380 93))) =
      donor := rfl

private theorem targetLayout :
    slice target 0 80 ++ (slice target 80 100 ++ (slice target 180 100 ++ (slice target 280 100 ++ slice target 380 93))) =
      target := rfl


private theorem atSource {s : State Word} (h : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory rfl h.wq, source_memory rfl h.gq, source_memory rfl h.projQ,
    source_memory rfl h.wk, source_memory rfl h.gk, source_memory rfl h.projK,
    source_memory rfl h.wo, source_memory rfl h.tokens⟩

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits target s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  obtain ⟨t, ran, value⟩ := local_mla_fa4_absorb_varlen_wgrad.ReferenceExecution.execute rest
    (relabel names.symm s) (atSource input) divisor
  obtain ⟨a, first, rest⟩ := split (pin ran donorLayout.symm)
  obtain ⟨b, second, rest⟩ := split rest
  obtain ⟨c, third, rest⟩ := split rest
  obtain ⟨d, fourth, fifth⟩ := split rest
  have firstRun := ReusedReferenceSource.Part1.execute M s a first
  have secondRun := ReusedReferenceSource.Part2.execute M (relabel names a) b ((relabel_inverse names.symm a).symm ▸ second)
  have thirdRun := ReusedReferenceSource.Part3.execute M (relabel names b) c ((relabel_inverse names.symm b).symm ▸ third)
  have fourthRun := ReusedReferenceSource.Part4.execute M (relabel names c) d ((relabel_inverse names.symm c).symm ▸ fourth)
  have fifthRun := ReusedReferenceSource.Part5.execute M (relabel names d) t ((relabel_inverse names.symm d).symm ▸ fifth)
  exact ⟨relabel names t, pin (firstRun.concat (secondRun.concat (thirdRun.concat (fourthRun.concat fifthRun)))) targetLayout,
    (relabel_mem names t "out" 0).trans value⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedReferenceExecution
