import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferencePreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceFrontSource.Softmax
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (nan32 positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (model)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.ProjectionPrefix (Input)
open local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open ReferenceFrontSource (targetBody donorBody former limits names slice)

noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 10500000
attribute [local irreducible] Transfers

private abbrev oldLimits := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev oldCode := slice local_mla_fa4_absorb_sink_dsink.SourceLayout.original 307 21

private def used : List RegionName := ["vadd_6", "vto_copy_18", "vcat_4", "vto_copy_23", "vsoftmax"]

private theorem checked (r : RegionName) (h : r ∈ used) : oldLimits r = former r := by
  have ports : used.all (fun q => decide (oldLimits q = former q)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ports r h)

private theorem bounded (M : Algebra Word) : Transfers M oldLimits former oldCode := by
  prove_bound_transfer checked

private theorem normalized_code : oldCode = slice donorBody 307 21 := rfl

private theorem undo (ren : Renaming) (s : State Word) : relabel ren.symm (relabel ren s) = s := by
  have twice : ren.symm.symm = ren := by
    cases ren
    simp only [Renaming.symm, Equiv.symm_symm]
  have cancel := relabel_inverse ren.symm s
  rwa [twice] at cancel

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Input s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 328) s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  let M := backend rest
  obtain ⟨a, initialized, heads, sink, mask⟩ := ReferencePreparation.execute rest s input
  obtain ⟨b, scoresRun, scores, savedSink⟩ :=
    local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceAttention.execute rest (relabel names.symm a) heads sink mask
  let c := relabel names b
  have attended := ReferenceFrontSource.Attention.transport M a b scoresRun
  obtain ⟨result, rows, nan⟩ :=
    local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities.execute (withBf16Sums rest) b scores savedSink
  have oldRows : Trace M oldLimits oldCode b result :=
    Eq.mp (congrArg (fun op => Trace op oldLimits oldCode b result) (normalization_backend rest)) rows
  have donorRun : Trace M former (slice donorBody 307 21) (relabel names.symm c) result :=
    (undo names b).symm ▸ (normalized_code ▸
      (show Trace M former oldCode b result from ⟨oldRows.ran, trace M oldLimits former oldCode (bounded M) b oldRows.safe⟩))
  have normalized := ReferenceFrontSource.Softmax.transport M c result donorRun
  have seeScores := concatenate_prefix (body := targetBody) (offset := 99) (count := 208) initialized attended
  exact ⟨relabel names result,
    concatenate_prefix (body := targetBody) (offset := 307) (count := 21) seeScores normalized,
    target_memory (names := names) (source := "vsoftmax") (by decide +kernel) nan⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceProbabilities
