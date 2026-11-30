import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceScoreSource.QueryRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceScoreSource.KeyRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_wgrad.Proofs.FP.ReferenceScoreSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalExecution

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.ReferenceForward

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.NonAbsorbWideScore hiding bounds arithmetic
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (append)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs keep)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferencePrepared (configured operandModel backend_agreement)
open ReferenceScoreSource (donorBody targetBody former limits names slice join transfer)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 11000000

private theorem attention_layout :
    original52.surfaceBody ++ original53.surfaceBody ++ original54.surfaceBody ++ original55.surfaceBody ++
      original56.surfaceBody ++ original57.surfaceBody ++ original58.surfaceBody =
        slice donorBody 273 40 := rfl

private theorem layout (code : List ComputeStmt) :
    slice code 203 35 ++ (slice code 238 35 ++ slice code 273 40) =
      slice code 203 110 := by
  unfold slice
  rw [← List.drop_drop (i := 35) (j := 238), ← List.take_add]
  rw [← List.drop_drop (i := 35) (j := 203), ← List.take_add]

attribute [local irreducible] relabel Kernels.original in
private theorem scores (rest : Algebra Word) (s : State Word) (ready : ReferenceProjection.Ready s) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 203 110) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  let cfg := configured rest
  let M := arithmetic rest
  let seed := relabel names.symm s
  have q := source_memory (names := names) (source := "vmm_1") (by decide +kernel) ready.heads.query
  have k := source_memory (names := names) (source := "vmm_2") (by decide +kernel) ready.heads.latent
  have v := source_memory (names := names) (source := "vmm_3") (by decide +kernel) ready.heads.keyValue
  have mask := source_memory (names := names) (source := "vmasked_fill") (by decide +kernel) ready.mask
  have weights := source_memory (names := names) (source := "vto_copy_6") (by decide +kernel) ready.weights
  obtain ⟨a, queryRun, query, queryFrame⟩ := local_mla_fa4_absorb_fwd.QueryRotary.original cfg seed q
  obtain ⟨b, keyRun, key, keyFrame⟩ :=
    local_mla_fa4_absorb_fwd.KeyRotary.original cfg a (keep queryFrame (by decide) k)
  have frame := queryFrame.append keyFrame
  obtain ⟨t, normalized, _, probability, _⟩ := original_chunk5_with_tail_bounds
    (withKeyWidth cfg) former local_mla_fa4_absorb_fwd.WitnessInput.original_tail_fits b
    (keep keyFrame (by decide) query) key (keep frame (by decide) mask)
    (keep frame (by decide) q) (keep frame (by decide) v) (keep frame (by decide) weights)
  have numerics : Trace (model (operandModel rest)) former (slice donorBody 203 110) seed t :=
    pin (queryRun.concat (keyRun.concat (pin normalized attention_layout))) (layout donorBody)
  have source : Trace M former (slice donorBody 203 110) seed t :=
    Eq.mp (congrArg (fun op => Trace op former (slice donorBody 203 110) seed t)
      (backend_agreement rest)) numerics
  have actual := transfer M _ _ s t
    (layout donorBody ▸ layout targetBody ▸ join ReferenceScoreSource.QueryRotary.correspondence
      (join ReferenceScoreSource.KeyRotary.correspondence ReferenceScoreSource.Attention.correspondence))
    (layout donorBody ▸ append (ReferenceScoreSource.QueryRotary.bounded M)
      (append (ReferenceScoreSource.KeyRotary.bounded M) (ReferenceScoreSource.Attention.bounded M)))
    source
  exact ⟨relabel names t, actual, target_memory (names := names) (by decide +kernel) probability⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (arithmetic rest) limits (targetBody.take 313) s t ∧
      MemoryAs t "vsoftmax" 262144 (fun _ => fp nan32) := by
  obtain ⟨a, projected, ready⟩ := ReferenceProjection.execute rest s input
  obtain ⟨t, forward, numerical⟩ := scores rest a ready
  exact ⟨t, concatenate_prefix (body := targetBody) (offset := 203) (count := 110) projected forward, numerical⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_wgrad.ReferenceForward
