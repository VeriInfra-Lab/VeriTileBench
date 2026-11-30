import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.InitialProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.SinkPreparation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceAttentionInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalScoreExecution
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf originalScorePorts)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd
open ProjectionPrelude (Inputs Prepared)
open NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open WitnessFrames (covered concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000

private abbrev arithmetic := SinkPreparation.backend
private abbrev limits :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev surface := SourceLayout.original
private abbrev standard :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.Kernels.original.surfaceBody

private theorem score_source : (standard.drop 283).take 24 = (surface.drop 283).take 24 := rfl

private theorem capacities :
    ∀ r n, (r,n) ∈ originalScorePorts → n ≤ sourceBounds ScoreSource.originalScoreNames limits r :=
  covered (by decide +kernel)

theorem output_model (rest : Algebra Word) :
    ReferenceOutput.backend (withKeyWidth rest) = arithmetic rest := by
  rw [← ReferenceOutput.normalization_backend]
  have reorder : withBf16Sums (withKeyWidth rest) = withKeyWidth (withBf16Sums rest) := rfl
  rw [reorder, Model.sink_model]

private theorem memory_after {M : Algebra Word} {code : List ComputeStmt} {s t : State Word}
    {r : RegionName} {n : Nat} {cells : Nat → Cell Word}
    (ran : Trace M limits code s t) (unchanged : code.all (avoids r) = Bool.true)
    (before : MemoryAs s r n cells) : MemoryAs t r n cells :=
  fun i inside => (preserved M r i code unchanged s t ran.ran).trans (before i inside)

private theorem prefix_keeps_prepared {s t : State Word} (rest : Algebra Word)
    (ran : Trace (arithmetic rest) limits ((surface.drop 80).take 19) s t)
    (p : Prepared "" s) : Prepared "" t :=
  ⟨memory_after ran (by decide +kernel) p.tokens,
    memory_after ran (by decide +kernel) p.queryWeight,
    memory_after ran (by decide +kernel) p.queryGain,
    memory_after ran (by decide +kernel) p.queryHeads,
    memory_after ran (by decide +kernel) p.keyWeight,
    memory_after ran (by decide +kernel) p.keyGain,
    memory_after ran (by decide +kernel) p.keyHeads,
    memory_after ran (by decide +kernel) p.outputWeight⟩

#axiomsClean score_source
#axiomsClean capacities
#axiomsClean output_model
#axiomsClean memory_after
#axiomsClean prefix_keeps_prepared

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (inputs : Inputs s)
    (sink : MemoryAs s "parameter7" 8 (fun _ => fp negativeInfinity)) :
    ∃ t, Trace (arithmetic rest) limits surface s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let extended := withKeyWidth (Model.before_key_width (withBf16Sums rest))
  obtain ⟨a, initial, packed, raw⟩ := InitialProjection.original extended s inputs sink
  obtain ⟨b, setup, sinkWords, mask⟩ := SinkPreparation.execute_original rest a raw
  obtain ⟨c, prep, ready⟩ := ReferenceAttentionInput.execute (withBf16Sums rest) b
    (prefix_keeps_prepared rest setup packed) mask
  obtain ⟨d, runScores, scores, _⟩ := ScoreExecution.originalScore extended limits c capacities
    ready.rotatedQuery ready.rotatedKey ready.masked ready.query ready.heads
  rw [score_source] at runScores
  have sinkReady := memory_after (prep.concat runScores) (by decide +kernel) sinkWords
  obtain ⟨t, tail, result⟩ := ReferenceOutput.execute (withKeyWidth rest) d scores sinkReady
  rw [output_model] at tail
  have at99 := concatenate_prefix (body := surface) initial setup
  have at283 := concatenate_prefix (body := surface) at99 prep
  have at307 := concatenate_prefix (body := surface) at283 runScores
  exact ⟨t, concatenate_tail (body := surface) at307 tail, result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceExecution

