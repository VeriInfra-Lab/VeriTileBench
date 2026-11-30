import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MaskReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceNormalize
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dx.Proofs.FP.ReferenceForwardTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferencePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp oldCausalWord original_chunk2_ports original_chunk3_ports original_chunk4_ports
   originalScorePorts originalScoreWrites witnessRest nan16)
open VeriTile.Triton.FP.Structural.RegisterRenaming (sourceBounds)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput (bounds)
open local_mla_fa4_nonabsorb_sink_fwd
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (memory concatenate_prefix concatenate_tail covered)
open local_mla_fa4_nonabsorb_sink_fwd.MiddleSource local_mla_fa4_nonabsorb_sink_fwd.ScoreSource

noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 21000000

private abbrev remaining (rest : Algebra Word) : Algebra Word :=
  projectionRest (SinkPreparation.literalRest rest)

private theorem capacities2 :
    ∀ r n, (r,n) ∈ original_chunk2_ports → n ≤ sourceBounds original2Names bounds r :=
  covered (by decide +kernel)

private theorem capacities3 :
    ∀ r n, (r,n) ∈ original_chunk3_ports → n ≤ sourceBounds original3Names bounds r :=
  covered (by decide +kernel)

private theorem capacities4 :
    ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ sourceBounds original4Names bounds r :=
  covered (by decide +kernel)

private theorem capacitiesScore :
    ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds originalScoreNames bounds r :=
  covered (by decide +kernel)

private theorem normalization : ReferenceNormalize.Capacity bounds := by
  constructor <;> decide +kernel

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_fwd.Kernels.original in
private theorem initial (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) bounds (local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.take 99) s t ∧
      ProjectionPrefix.Projected "" t ∧
      MemoryAs t "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  obtain ⟨a, ranA, projected, sink⟩ := ProjectionPrefix.original_projection rest s inputs
  obtain ⟨b, ranB, sinkWords, frameB⟩ :=
    SinkSource.original_trace rest bounds a (by decide +kernel) (by decide +kernel)
      (by decide +kernel) sink
  obtain ⟨t, ranC, maskWords, frameC⟩ :=
    MaskReuse.execute_mask (witnessRest (remaining rest)) bounds b (by decide +kernel) (by decide +kernel)
  have ranMask : Trace (SinkPreparation.model rest) bounds
      ((local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody.drop 90).take 9) b t := by
    rw [SinkSource.base_model]
    exact ranC
  have keep (r : RegionName) (a1 : r ≠ "vmul_7") (a2 : r ≠ "vto_copy_14")
      (a3 : r ≠ "vtriu") (a4 : r ≠ "vmasked_fill") (i : Nat) :
      t.mem r i = a.mem r i :=
    (frameC r i a3 a4).trans (frameB r i a1 a2)
  have ran90 := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ranA ranB
  refine ⟨t, concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ran90 ranMask, ?_, ?_, maskWords⟩
  · exact ⟨memory (keep "input0" (by decide) (by decide) (by decide) (by decide)) projected.tokens,
      memory (keep "vto_copy" (by decide) (by decide) (by decide) (by decide)) projected.queryProjection,
      memory (keep "vto_copy_1" (by decide) (by decide) (by decide) (by decide)) projected.queryGamma,
      memory (keep "vto_copy_2" (by decide) (by decide) (by decide) (by decide)) projected.queryHeads,
      memory (keep "vto_copy_3" (by decide) (by decide) (by decide) (by decide)) projected.keyProjection,
      memory (keep "vto_copy_4" (by decide) (by decide) (by decide) (by decide)) projected.keyGamma,
      memory (keep "vto_copy_5" (by decide) (by decide) (by decide) (by decide)) projected.keyHeads,
      memory (keep "vto_copy_6" (by decide) (by decide) (by decide) (by decide)) projected.outputWeights⟩
  · exact memory (fun i => frameC "vto_copy_14" i (by decide) (by decide)) sinkWords

#axiomsClean initial

attribute [local irreducible] local_mla_fa4_nonabsorb_sink_fwd.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : ProjectionPrefix.Inputs s) :
    ∃ t, Trace (SinkPreparation.model rest) BufferBounds.bounds (Kernels.original.surfaceBody.take 333) s t ∧
      MemoryAs t "vsoftmax" 264192 (fun _ => fp nan32) := by
  obtain ⟨a, ranA, projected, sink, masked⟩ := initial rest s inputs
  obtain ⟨b, ⟨ranB, tokens, maskB, queryB, keyB, gammaB, headB, weightB⟩, frameB⟩ :=
    MiddleOriginal.run_original2 (remaining rest) bounds a capacities2 projected.tokens masked
      projected.queryProjection projected.queryGamma projected.queryHeads projected.keyProjection
      projected.keyGamma projected.keyHeads projected.outputWeights
  obtain ⟨c, ⟨ranC, maskC, queryC, latentC, headC, weightC⟩, frameC⟩ :=
    MiddleOriginal.run_original3 (remaining rest) bounds b capacities3 tokens maskB queryB
      keyB gammaB headB weightB
  obtain ⟨d, ⟨ranD, rotaryQ, rotaryK, maskD, queryD, headD, weightD⟩, frameD⟩ :=
    MiddleOriginal.run_original4 (remaining rest) bounds c capacities4 maskC queryC latentC headC weightC
  obtain ⟨e, ranE, score, frameE⟩ :=
    ScoreExecution.originalScore (remaining rest) bounds d capacitiesScore rotaryQ rotaryK maskD queryD headD
  have keptSink : MemoryAs e "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) :=
    memory (fun i => (frameE "vto_copy_14" i (by decide +kernel)).trans
      ((frameD "vto_copy_14" i (by decide +kernel)).trans
        ((frameC "vto_copy_14" i (by decide +kernel)).trans
          (frameB "vto_copy_14" i (by decide +kernel))))) sink
  obtain ⟨t, ranTail, probability⟩ :=
    ReferenceNormalize.execute rest bounds normalization e score keptSink
  rw [SinkSource.base_model] at ranA ranTail ⊢
  have ran156 := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ranA ranB
  have ran213 := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ran156 ranC
  have ran283 := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ran213 ranD
  have ran307 := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ran283 ranE
  have checked := concatenate_prefix (body := local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody) ran307 ranTail
  exact ⟨t, ReferenceForwardTransfer.execute _ s t checked, probability⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dx.ReferencePrefix
