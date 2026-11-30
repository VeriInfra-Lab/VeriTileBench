import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.SinkReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.SinkReferenceAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.Adjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceAttentionSource.FirstDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.InputGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dx.Proofs.FP.ReferenceTailSource.Write
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_hd256_absorb_dx.GradientModel (withLiterals)
open local_mla_fa4_hd256_absorb_sink_dx
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferencePrefix (Inputs)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 11500000

private abbrev body := local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_hd256_absorb_reuse_sink_dx.WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev savedNames := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.names
private abbrev gradientNames := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.names

private abbrev configure (rest : Algebra Word) := withBf16Add (withBf16Negate (withLiterals rest))

abbrev backend (rest : Algebra Word) := arithmetic (configure rest)

open local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource (slice donorBody targetBody former)

private theorem layout (code : List ComputeStmt) :
    slice code 307 72 ++ slice code 379 4 = slice code 307 76 := by
  unfold slice
  rw [← List.drop_drop (i := 72) (j := 307), ← List.take_add]

private theorem through_adjoint (M : Algebra Word) (s t : State Word)
    (prior : Trace M former (slice donorBody 307 76) (relabel savedNames.symm s) t) :
    Trace M limits (slice targetBody 307 76) s (relabel savedNames t) := by
  have source := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.join
    local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Adjoint.correspondence
    local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.FirstDot.correspondence
  have safe := append (local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Adjoint.bounded M)
    (local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.FirstDot.bounded M)
  exact local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.transfer M _ _ s t
    (layout donorBody ▸ layout targetBody ▸ source) (layout donorBody ▸ safe) prior

private theorem undo (names : Renaming) (s : State Word) : relabel names.symm (relabel names s) = s := by
  have involution : names.symm.symm = names := by cases names; simp only [Renaming.symm, Equiv.symm_symm]
  have inverse := relabel_inverse names.symm s
  rwa [involution] at inverse

private theorem dot_port (s : State Word) :
    (relabel gradientNames.symm s).mem "vbmm_4" 0 = s.mem "vbmm_4" 0 := rfl

private theorem saved_dot_port (s : State Word) :
    (relabel savedNames s).mem "vbmm_4" 0 = s.mem "vbmm_4" 0 := rfl

private theorem output_port (s : State Word) :
    (relabel gradientNames s).mem "out" 0 = s.mem "out" 0 := rfl

private theorem store_layout :
    (local_mla_fa4_hd256_absorb_dx.Kernels.original.surfaceBody.drop 662) = (local_mla_fa4_hd256_absorb_dx.Kernels.original.surfaceBody.drop 662).take 9 := rfl

private theorem kernel_tail : (body.drop 682).take 9 = body.drop 682 := rfl

attribute [local irreducible] relabel local_mla_fa4_hd256_absorb_reuse_sink_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = nan := by
  let op := configure rest
  obtain ⟨a, setup, ready⟩ := local_mla_fa4_hd256_absorb_reuse_sink_dx.SinkPreparation.execute op s input sink
  obtain ⟨oldScore, scores, infinite, sinkWord, _⟩ := local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAttention.execute op
    (relabel savedNames.symm a) ready
  let b := relabel savedNames oldScore
  have attention := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceAttentionSource.Attention.transport (backend rest) a oldScore scores
  obtain ⟨oldDot, backprop, dotWord⟩ := local_mla_fa4_hd256_absorb_sink_dx.SinkReferenceAdjoint.execute op oldScore infinite sinkWord
  have attached : Trace (backend rest) former (slice donorBody 307 76)
      (relabel savedNames.symm b) oldDot := (undo savedNames oldScore).symm ▸ backprop
  let c := relabel savedNames oldDot
  have adjoint := through_adjoint (backend rest) b oldDot attached
  have derivative : (relabel gradientNames.symm c).mem "vbmm_4" 0 = nan := by
    rw [dot_port]
    exact (saved_dot_port oldDot).trans dotWord
  obtain ⟨oldGradient, gradient, hasGradient⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceGradientTail.execute op
    (relabel gradientNames.symm c) derivative
  let d := relabel gradientNames oldGradient
  have tail := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.InputGradient.transport (backend rest) c oldGradient gradient
  obtain ⟨oldResult, written, seen⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.original (withBf16Negate (withLiterals rest))
    oldGradient hasGradient
  have storeRun := local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceTailSource.Write.transport (backend rest) d oldResult
    ((undo gradientNames oldGradient).symm ▸ pin written store_layout)
  have throughAttention := concatenate_prefix (body := body) (offset := 99) (count := 208) setup attention
  have throughAdjoint := concatenate_prefix (body := body) (offset := 307) (count := 76) throughAttention adjoint
  have throughGrad := concatenate_prefix (body := body) (offset := 383) (count := 299) throughAdjoint tail
  exact ⟨relabel gradientNames oldResult,
    concatenate_tail (body := body) (offset := 682) throughGrad (pin storeRun kernel_tail),
    (output_port oldResult).trans seen⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dx.ReferenceExecution
