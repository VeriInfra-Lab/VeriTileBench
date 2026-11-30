import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.ReferenceExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part1
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part2
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part3
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part4
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part5
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.ReferenceSource.Part6

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf arithmetic)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReferenceSource (donor target former limits slice names join)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 24000000

private theorem sourceLayout : slice donor 0 80 ++ (slice donor 80 65 ++ (slice donor 145 80 ++ (slice donor 225 87 ++ (slice donor 312 112 ++ (slice donor 424 62))))) = donor := rfl
private theorem destinationLayout : slice target 0 80 ++ (slice target 80 65 ++ (slice target 145 80 ++ (slice target 225 87 ++ (slice target 312 112 ++ (slice target 424 62))))) = target := rfl

private theorem aligned : ProgramCorrespondence names donor target :=
  sourceLayout ▸ destinationLayout ▸ join ReferenceSource.Part1.correspondence (join ReferenceSource.Part2.correspondence (join ReferenceSource.Part3.correspondence (join ReferenceSource.Part4.correspondence (join ReferenceSource.Part5.correspondence (ReferenceSource.Part6.correspondence)))))

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) donor :=
  sourceLayout ▸ append (ReferenceSource.Part1.bounded M) (append (ReferenceSource.Part2.bounded M) (append (ReferenceSource.Part3.bounded M) (append (ReferenceSource.Part4.bounded M) (append (ReferenceSource.Part5.bounded M) ((ReferenceSource.Part6.bounded M))))))

private theorem input_at {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory rfl input.wq, source_memory rfl input.gq, source_memory rfl input.projQ,
    source_memory rfl input.wk, source_memory rfl input.gk, source_memory rfl input.projK,
    source_memory rfl input.wo, source_memory rfl input.tokens⟩

attribute [local irreducible] relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits target s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let M := backend rest
  obtain ⟨t, ran, word⟩ := local_mla_fa4_te_rope_mtp_absorb_wgrad.ReferenceExecution.execute rest (relabel names.symm s)
    (input_at input) divisor
  have safe := trace M former (sourceBounds names limits) _ (bounds M) _ ran.safe
  exact ⟨relabel names t, aligned.transfer_trace M limits s t ran.ran safe,
    (relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.ReferenceExecution
