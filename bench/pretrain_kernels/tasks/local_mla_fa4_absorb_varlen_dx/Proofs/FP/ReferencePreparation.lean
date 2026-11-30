import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.Weights
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.RotaryAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.QProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.KeyProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.QRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.KeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.HeadScores
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.Softmax
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferencePrefixSource.Probability
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferencePreparation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp nan16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory)
open ReferencePrefixSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 13000000

private theorem read_inputs {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.wq,
    source_memory (names := names) (by decide +kernel) input.gq,
    source_memory (names := names) (by decide +kernel) input.projQ,
    source_memory (names := names) (by decide +kernel) input.wk,
    source_memory (names := names) (by decide +kernel) input.gk,
    source_memory (names := names) (by decide +kernel) input.projK,
    source_memory (names := names) (by decide +kernel) input.wo,
    source_memory (names := names) (by decide +kernel) input.tokens⟩

private theorem layout (p : List ComputeStmt) :
    slice p 0 80 ++ (slice p 80 64 ++ (slice p 144 38 ++ (slice p 182 57 ++ (slice p 239 57 ++ (slice p 296 35 ++ (slice p 331 35 ++ (slice p 366 14 ++ (slice p 380 26 ++ (slice p 406 5))))))))) = p.take 411 := by
  unfold slice
  simp only [List.drop_zero]
  rw [← List.drop_drop (i := 26) (j := 380), ← List.take_add,
    ← List.drop_drop (i := 14) (j := 366), ← List.take_add,
    ← List.drop_drop (i := 35) (j := 331), ← List.take_add,
    ← List.drop_drop (i := 35) (j := 296), ← List.take_add,
    ← List.drop_drop (i := 57) (j := 239), ← List.take_add,
    ← List.drop_drop (i := 57) (j := 182), ← List.take_add,
    ← List.drop_drop (i := 38) (j := 144), ← List.take_add,
    ← List.drop_drop (i := 64) (j := 80), ← List.take_add, ← List.take_add]

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) :
    ∃ t, Trace (backend rest) limits (targetBody.take 411) s t ∧
      t.mem "vto_copy_23" 0 = bf nan16 ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let M := backend rest
  obtain ⟨t, ran, word, normalized⟩ := local_mla_fa4_absorb_varlen_fwd.ReferenceExecution.first_probability rest
    (relabel names.symm s) divisor (read_inputs input)
  have binding : ProgramCorrespondence names (donorBody.take 411) (targetBody.take 411) := by
    rw [← layout donorBody, ← layout targetBody]
    exact (join ReferencePrefixSource.Weights.correspondence (join ReferencePrefixSource.RotaryAngles.correspondence (join ReferencePrefixSource.Mask.correspondence (join ReferencePrefixSource.QProjection.correspondence (join ReferencePrefixSource.KeyProjection.correspondence (join ReferencePrefixSource.QRotation.correspondence (join ReferencePrefixSource.KeyRotation.correspondence (join ReferencePrefixSource.HeadScores.correspondence (join ReferencePrefixSource.Softmax.correspondence ReferencePrefixSource.Probability.correspondence)))))))))
  have caps : Transfers M former (sourceBounds names limits) (donorBody.take 411) := by
    rw [← layout donorBody]
    exact (append (ReferencePrefixSource.Weights.bounded M) (append (ReferencePrefixSource.RotaryAngles.bounded M) (append (ReferencePrefixSource.Mask.bounded M) (append (ReferencePrefixSource.QProjection.bounded M) (append (ReferencePrefixSource.KeyProjection.bounded M) (append (ReferencePrefixSource.QRotation.bounded M) (append (ReferencePrefixSource.KeyRotation.bounded M) (append (ReferencePrefixSource.HeadScores.bounded M) (append (ReferencePrefixSource.Softmax.bounded M) (ReferencePrefixSource.Probability.bounded M))))))))))
  exact ⟨relabel names t, transfer M _ _ s t binding caps ran,
    (relabel_mem names t "vto_copy_23" 0).trans word,
    (relabel_mem names t "vsoftmax" 0).trans normalized⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ReferencePreparation
