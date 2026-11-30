import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_wgrad.Proofs.FP.ReferencePreparationSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.OriginalProjection

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceSink

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_fwd.Model (before_key_width sink_model)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation (scale narrow trace_and_readback)
open ReferencePreparationSource (donorBody former slice)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers

private abbrev backend := local_mla_fa4_absorb_sink_dsink.SinkPreparation.backend
private abbrev scaleCode := (scale 8 "vmul_7").surfaceBody
private abbrev narrowCode := (narrow 8 "vmul_7" "vto_copy_18").surfaceBody

private def sinkNames : Renaming :=
  ⟨(Equiv.swap ("r17_z" : RegName) "r19_z").trans (Equiv.swap "r17_value" "r19_value"), Equiv.refl _⟩

private theorem sink_binding :
    ProgramCorrespondence sinkNames (scaleCode ++ narrowCode) (slice donorBody 80 5 ++ slice donorBody 94 5) := by
  prove_reduction_correspondence

attribute [local irreducible] relabel in
theorem prepare (rest : Algebra Word) (s : State Word) (raw : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (backend rest) former (slice donorBody 80 5 ++ slice donorBody 94 5) s t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf local_mla_fa4_nonabsorb_sink_fwd.SinkLogits.negativeInf16) := by
  let widths := withKeyWidth (withBf16Sums rest)
  let b := sourceBounds sinkNames former
  obtain ⟨t, ran, word, _⟩ := trace_and_readback widths b "vmul_7" "vto_copy_18"
    (relabel sinkNames.symm s) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (source_memory (names := sinkNames) (by decide +kernel) raw)
  have modelAgreement := sink_model (withBf16Sums rest)
  rw [modelAgreement] at ran
  exact ⟨relabel sinkNames t, sink_binding.transfer_trace (backend rest) former s t ran.ran ran.safe,
    target_memory (names := sinkNames) (by decide +kernel) word⟩

private def maskRegisters : List (RegName × RegName) :=
  [("r17_z", "r18_z"), ("r16_z", "r17_z"), ("r17_value", "r18_value"), ("r16_value", "r17_value")]

private def maskNames : Renaming :=
  ⟨maskRegisters.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _), Equiv.refl _⟩

private abbrev maskBody := (local_mla_fa4_absorb_fwd.Kernels.original.surfaceBody.drop 80).take 9
private abbrev maskLimits := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds

private theorem mask_binding :
    ProgramCorrespondence maskNames maskBody (slice donorBody 85 9) := by
  prove_reduction_correspondence

private theorem mask_capacity (r : RegionName) (used : r ∈ (["vtriu", "vmasked_fill"] : List RegionName)) :
    maskLimits r = sourceBounds maskNames former r := by
  have checked : (["vtriu", "vmasked_fill"] : List RegionName).all
      (fun p => decide (maskLimits p = sourceBounds maskNames former p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem mask_transfer (M : Algebra Word) :
    Transfers M maskLimits (sourceBounds maskNames former) maskBody := by
  prove_bound_transfer mask_capacity

attribute [local irreducible] relabel in
theorem mask (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) former (slice donorBody 85 9) s t ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨t, ran, words, _⟩ := local_mla_fa4_absorb_fwd.OriginalMask.execute (before_key_width (withBf16Sums rest))
    (relabel maskNames.symm s)
  let M := backend rest
  exact ⟨relabel maskNames t, mask_binding.transfer_trace M former s t ran.ran
    (trace M maskLimits (sourceBounds maskNames former) maskBody (mask_transfer M) _ ran.safe),
    target_memory (names := maskNames) (by decide +kernel) words⟩

#axiomsClean prepare
#axiomsClean mask

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_wgrad.ReferenceSink
