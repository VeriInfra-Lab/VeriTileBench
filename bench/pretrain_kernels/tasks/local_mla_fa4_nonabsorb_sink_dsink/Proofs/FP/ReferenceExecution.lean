import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_dsink.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.ProjectionPrefix
  (Inputs Projected original_projection)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames
  (concatenate_prefix concatenate_tail)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 21000000

private abbrev limits := WitnessInput.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev sinkSetup := (body.drop 80).take 19

private theorem projected_frames :
    (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
      "vto_copy_5", "vto_copy_6"] : List RegionName).all
      (fun r => sinkSetup.all (avoids r)) = Bool.true := by decide +kernel

private theorem keep {M : Algebra Word} {s t : State Word} {r : RegionName} {n : Nat} {word : Nat → Cell Word}
    (ran : Trace M limits sinkSetup s t)
    (port : r ∈ (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
      "vto_copy_5", "vto_copy_6"] : List RegionName)) (before : MemoryAs s r n word) : MemoryAs t r n word :=
  fun i live => (preserved M r i _ (List.all_eq_true.mp projected_frames r port) s t ran.ran).trans (before i live)

private theorem keepProjected {M : Algebra Word} {s t : State Word} (ran : Trace M limits sinkSetup s t)
    (p : Projected "" s) : Projected "" t :=
  ⟨keep ran (by decide) p.tokens, keep ran (by decide) p.queryProjection,
   keep ran (by decide) p.queryGamma, keep ran (by decide) p.queryHeads,
   keep ran (by decide) p.keyProjection, keep ran (by decide) p.keyGamma,
   keep ran (by decide) p.keyHeads, keep ran (by decide) p.outputWeights⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, ran, projected, rawSink⟩ := original_projection (withBf16Sums rest) s input
  have at80 := ReferenceSource.initial (backend rest) s a (normalization_backend rest ▸ ran)
  obtain ⟨b, sinkRun, sink, mask⟩ := ReferenceSink.execute rest a rawSink
  have at99 := concatenate_prefix (body := body) at80 sinkRun
  obtain ⟨c, middleRun, scores, saved⟩ := ReferenceAttention.execute rest b (keepProjected sinkRun projected) mask sink
  have at307 := concatenate_prefix (body := body) at99 middleRun
  obtain ⟨t, tailRun, result⟩ := ReferenceTail.execute rest c scores saved
  exact ⟨t, concatenate_tail (body := body) at307 tailRun, result⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_dsink.ReferenceExecution
