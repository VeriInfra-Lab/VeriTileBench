import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.SinkProbability
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 nan32)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory
  (source_memory target_memory)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 19000000

private def names : Renaming :=
  ⟨Equiv.refl _, (Equiv.swap ("vto_copy_14" : RegionName) "vto_copy_18").trans
    (Equiv.swap "vto_copy_22" "vto_copy_23")⟩

private abbrev limits := BufferBounds.bounds
private abbrev donorLimits := sourceBounds names limits

private abbrev donor :=
  (SinkConcatenation.originalCode 264192).surfaceBody ++
    ((SinkWidening.originalCode 264192).surfaceBody ++ (SinkSoftmaxStages.originalCode 264192).surfaceBody)

private theorem source :
    ProgramCorrespondence names donor ((SourceLayout.original.drop 307).take 21) := by
  prove_reduction_correspondence

#axiomsClean source

attribute [local irreducible] SinkConcatenation.runOriginal SinkWidening.runOriginal
  SinkSoftmaxStages.runOriginal in
private theorem normalized (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) donorLimits donor s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  let a := (SinkConcatenation.runOriginal (SinkPreparation.model rest) 264192 s).val
  let b := (SinkWidening.runOriginal rest 264192 a).val
  let t := (SinkSoftmaxStages.runOriginal rest 264192 b).val
  have concat : Trace (SinkPreparation.model rest) donorLimits
      (SinkConcatenation.originalCode 264192).surfaceBody s a :=
    ⟨(SinkConcatenation.runOriginal (SinkPreparation.model rest) 264192 s).property,
      SinkConcatenation.safeOriginal (SinkPreparation.model rest) 264192 s donorLimits
        (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have wide : Trace (SinkPreparation.model rest) donorLimits
      (SinkWidening.originalCode 264192).surfaceBody a b :=
    ⟨(SinkWidening.runOriginal rest 264192 a).property,
      SinkWidening.safeOriginal rest 264192 a donorLimits
        (by decide) (by decide +kernel) (by decide +kernel)⟩
  have normalized : Trace (SinkPreparation.model rest) donorLimits
      (SinkSoftmaxStages.originalCode 264192).surfaceBody b t :=
    ⟨(SinkSoftmaxStages.runOriginal rest 264192 b).property,
      SinkSoftmaxStages.safeOriginal rest 264192 b donorLimits (by decide +kernel) (by decide +kernel)⟩
  have concatenated := SinkLogits.original_concatenation rest s scores sinks
  have extended := SinkLogits.original_widening rest a concatenated
  exact ⟨t, concat.concat (wide.concat normalized), SinkProbability.original_memory rest 264192 b extended⟩

#axiomsClean normalized

private theorem score_region : names.regions "vadd_6" = "vadd_6" := by decide +kernel
private theorem sink_region : names.regions "vto_copy_14" = "vto_copy_18" := by decide +kernel
private theorem probability_region : names.regions "vsoftmax" = "vsoftmax" := by decide +kernel

#axiomsClean score_region
#axiomsClean sink_region
#axiomsClean probability_region

attribute [local irreducible] relabel names Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits ((SourceLayout.original.drop 307).take 21) s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  obtain ⟨t, ran, data⟩ := normalized rest (relabel names.symm s)
    (source_memory score_region scores) (source_memory sink_region sinks)
  obtain ⟨done, safe⟩ := source.transfer (SinkPreparation.model rest) limits s t ran.ran ran.safe
  exact ⟨relabel names t, ⟨done, safe⟩, target_memory probability_region data⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceProbabilities
