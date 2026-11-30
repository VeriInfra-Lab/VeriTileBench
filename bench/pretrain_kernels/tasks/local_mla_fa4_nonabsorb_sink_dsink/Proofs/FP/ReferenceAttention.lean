import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceTail
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MiddleOriginal
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceAttention

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf oldCausalWord original_chunk2_ports original_chunk3_ports original_chunk4_ports
   originalScorePorts witnessRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open MiddleSource (original2Names original3Names original4Names)
open ScoreSource (originalScoreNames)
open WitnessFrames (covered)
open ProjectionPrefix (Projected)
open RenamedMemory (source_memory target_memory)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 21000000

private abbrev former := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev limits := WitnessInput.bounds
private abbrev donor := VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev target := Kernels.original.surfaceBody
private abbrev names := ReferenceSource.names

private abbrev remaining (rest : Algebra Word) :=
  projectionRest (VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.SinkPreparation.literalRest
    (withBf16Sums rest))

private theorem capacities2 :
    ∀ r n, (r,n) ∈ original_chunk2_ports → n ≤ sourceBounds original2Names former r :=
  covered (by decide +kernel)

private theorem capacities3 :
    ∀ r n, (r,n) ∈ original_chunk3_ports → n ≤ sourceBounds original3Names former r :=
  covered (by decide +kernel)

private theorem capacities4 :
    ∀ r n, (r,n) ∈ original_chunk4_ports → n ≤ sourceBounds original4Names former r :=
  covered (by decide +kernel)

private theorem capacitiesScore :
    ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds originalScoreNames former r :=
  covered (by decide +kernel)

private theorem layout :
    (donor.drop 99).take 57 ++ ((donor.drop 156).take 57 ++ ((donor.drop 213).take 70 ++
      (donor.drop 283).take 24)) = (donor.drop 99).take 208 := rfl

private theorem renamed_projected {s : State Word} (input : Projected "" s) : Projected "" (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.tokens,
   source_memory (names := names) (by decide +kernel) input.queryProjection,
   source_memory (names := names) (by decide +kernel) input.queryGamma,
   source_memory (names := names) (by decide +kernel) input.queryHeads,
   source_memory (names := names) (by decide +kernel) input.keyProjection,
   source_memory (names := names) (by decide +kernel) input.keyGamma,
   source_memory (names := names) (by decide +kernel) input.keyHeads,
   source_memory (names := names) (by decide +kernel) input.outputWeights⟩

private abbrev Mask (s : State Word) := MemoryAs s "vmasked_fill" 32768 (fun i => bf (oldCausalWord i))
private abbrev Scores (s : State Word) := MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16)

private theorem sink_frame :
    ((target.drop 99).take 208).all (avoids "vto_copy_18") = Bool.true := by decide +kernel

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (projected : Projected "" s) (mask : Mask s)
    (sink : MemoryAs s "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (backend rest) limits ((target.drop 99).take 208) s t ∧ Scores t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) := by
  let seed := relabel names.symm s
  have inputs : Projected "" seed := renamed_projected projected
  have maskSeed : Mask seed :=
    source_memory (names := names) (by decide +kernel) mask
  obtain ⟨b, ⟨ranB, tokens, maskB, queryB, keyB, gammaB, headB, weightB⟩, _⟩ :=
    MiddleOriginal.run_original2 (remaining rest) former seed capacities2 inputs.tokens maskSeed
      inputs.queryProjection inputs.queryGamma inputs.queryHeads inputs.keyProjection
      inputs.keyGamma inputs.keyHeads inputs.outputWeights
  obtain ⟨c, ⟨ranC, maskC, queryC, latentC, headC, weightC⟩, _⟩ :=
    MiddleOriginal.run_original3 (remaining rest) former b capacities3 tokens maskB queryB keyB gammaB headB weightB
  obtain ⟨d, ⟨ranD, rotaryQ, rotaryK, maskD, queryD, headD, _⟩, _⟩ :=
    MiddleOriginal.run_original4 (remaining rest) former c capacities4 maskC queryC latentC headC weightC
  obtain ⟨t, ranE, score, _⟩ :=
    ScoreExecution.originalScore (remaining rest) former d capacitiesScore rotaryQ rotaryK maskD queryD headD
  have combined := pin (ranB.concat (ranC.concat (ranD.concat ranE))) layout
  have expected : Trace (backend rest) former ((donor.drop 99).take 208) seed t := by
    rw [← normalization_backend, SinkSource.base_model]
    exact combined
  have bound := ReferenceSource.middle (backend rest) s t expected
  have saved : MemoryAs (relabel names t) "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16) :=
    fun i live => (preserved _ "vto_copy_18" i _ sink_frame s _ bound.ran).trans (sink i live)
  exact ⟨relabel names t, bound, target_memory (names := names) (by decide +kernel) score, saved⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceAttention
