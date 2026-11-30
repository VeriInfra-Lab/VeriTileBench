import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.OriginalMiddleDonor
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.OriginalMiddleBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp oldCausalWord headLane originalScorePorts originalScoreWrites nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.StaticRegionFrame (avoidsRegion run_preserves)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open ProjectionPrelude (Inputs Prepared)
open NormalizationWords (withKeyWidth)
open WitnessFrames (memory covered concatenate_prefix concatenate_tail)
open RenamedMemory (source_memory target_memory)
open MiddleSource (originalNames)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.WitnessInput (bounds)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21000000

private abbrev standardSource :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody

private theorem sink_source :
    (standardSource.drop 80).take 10 = (Kernels.original.surfaceBody.drop 80).take 10 := rfl

private theorem score_source :
    (standardSource.drop 283).take 24 = (Kernels.original.surfaceBody.drop 283).take 24 := rfl

private theorem tail_source :
    standardSource.drop 307 = Kernels.original.surfaceBody.drop 307 := rfl

private theorem prepared_after_sink {s t : State Word} (known : Prepared "" s)
    (frame : ∀ (r : RegionName) (i : Nat), r ≠ "vmul_7" → r ≠ "vto_copy_14" → t.mem r i = s.mem r i) :
    Prepared "" t :=
  ⟨memory (fun i => frame "input0" i (by decide) (by decide)) known.tokens,
   memory (fun i => frame "vto_copy" i (by decide) (by decide)) known.queryWeight,
   memory (fun i => frame "vto_copy_1" i (by decide) (by decide)) known.queryGain,
   memory (fun i => frame "vto_copy_2" i (by decide) (by decide)) known.queryHeads,
   memory (fun i => frame "vto_copy_3" i (by decide) (by decide)) known.keyWeight,
   memory (fun i => frame "vto_copy_4" i (by decide) (by decide)) known.keyGain,
   memory (fun i => frame "vto_copy_5" i (by decide) (by decide)) known.keyHeads,
   memory (fun i => frame "vto_copy_6" i (by decide) (by decide)) known.outputWeight⟩

private theorem prepared_source {s : State Word} (known : Prepared "" s) :
    Prepared "" (relabel originalNames.symm s) :=
  ⟨source_memory (by decide +kernel) known.tokens,
   source_memory (by decide +kernel) known.queryWeight,
   source_memory (by decide +kernel) known.queryGain,
   source_memory (by decide +kernel) known.queryHeads,
   source_memory (by decide +kernel) known.keyWeight,
   source_memory (by decide +kernel) known.keyGain,
   source_memory (by decide +kernel) known.keyHeads,
   source_memory (by decide +kernel) known.outputWeight⟩

private theorem capacities :
    ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds ScoreSource.originalScoreNames bounds r :=
  covered (by decide +kernel)

private theorem normalization : OriginalNormalizeScores.Capacity bounds := by
  constructor <;> decide +kernel

private theorem output : OriginalOutput.Capacity bounds := by
  constructor <;> decide +kernel

private theorem keeps_sink :
    ((Kernels.original.surfaceBody.drop 90).take 193).all (avoidsRegion "vto_copy_14") = Bool.true := by
  decide +kernel

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (Model.backend rest) bounds Kernels.original.surfaceBody s t ∧
      t.mem "out" 0 = bf nan16 := by
  let extended := withKeyWidth (Model.before_key_width rest)
  obtain ⟨a, initial, packed, rawSink⟩ := ProjectionPrefix.original extended s inputs sink
  obtain ⟨b, sinkRun, sinkCells, sinkFrame⟩ := SinkSource.original_trace (withKeyWidth rest) bounds a
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rawSink
  rw [Model.sink_model rest, sink_source] at sinkRun
  have ready := prepared_source (prepared_after_sink packed sinkFrame)
  obtain ⟨d, donorRun, data⟩ := OriginalMiddleDonor.execute rest (relabel originalNames.symm b) ready
  let c := relabel originalNames d
  have mid : Trace (Model.backend rest) bounds ((Kernels.original.surfaceBody.drop 90).take 193) b c :=
    MiddleSource.original_source.transfer_trace (Model.backend rest) bounds b d donorRun.ran
      (OriginalMiddleBounds.safe (Model.backend rest) _ donorRun.safe)
  have mask := target_memory (by decide +kernel : originalNames.regions "vmasked_fill" = "vmasked_fill") data.masked
  have q := target_memory (by decide +kernel : originalNames.regions "vcat" = "vcat") data.rotatedQuery
  have k := target_memory (by decide +kernel : originalNames.regions "vcat_1" = "vcat_1") data.rotatedKey
  have query := target_memory (by decide +kernel : originalNames.regions "vmm_1" = "vmm_1") data.query
  have heads := target_memory (by decide +kernel : originalNames.regions "vmm_3" = "vmm_3") data.heads
  have weights := target_memory (by decide +kernel : originalNames.regions "vto_copy_6" = "vto_copy_6") data.outputWeight
  obtain ⟨e, scored, score, frame⟩ :=
    ScoreExecution.originalScore extended bounds c capacities q k mask query heads
  rw [score_source] at scored
  have sinkReady : MemoryAs e "vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16) := by
    intro i inside
    exact (frame "vto_copy_14" i (by decide +kernel)).trans
      ((run_preserves (Model.backend rest) keeps_sink mid.ran i).trans (sinkCells i inside))
  obtain ⟨t, tail, observed⟩ := OriginalSuffix.execute (withKeyWidth rest) bounds e normalization output
    score sinkReady (memory (fun i => frame "vmm_3" i (by decide +kernel)) heads)
    (memory (fun i => frame "vto_copy_6" i (by decide +kernel)) weights)
  rw [Model.sink_model rest, tail_source] at tail
  have at90 := concatenate_prefix (body := Kernels.original.surfaceBody) initial sinkRun
  have at283 := concatenate_prefix (body := Kernels.original.surfaceBody) at90 mid
  have at307 := concatenate_prefix (body := Kernels.original.surfaceBody) at283 scored
  exact ⟨t, concatenate_tail (body := Kernels.original.surfaceBody) at307 tail, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.OriginalExecution
