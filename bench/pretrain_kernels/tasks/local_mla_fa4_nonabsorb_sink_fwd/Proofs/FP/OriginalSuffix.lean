import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalNormalizeScores
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalSuffix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16 headLane witnessRest)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd.KeyNormalization (retain_words)
open SinkLogits (negativeInf16)

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 13000000

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (normalization : OriginalNormalizeScores.Capacity limits)
    (projection : OriginalOutput.Capacity limits)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sink : MemoryAs s "vto_copy_14" 8 (fun _ => bf negativeInf16))
    (heads : MemoryAs s "vmm_3" 524288
      (fun i => bf (headLane Bool.false (decide (i % 256 = 0)))))
    (outputWeights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (SinkPreparation.model rest) limits (Kernels.original.surfaceBody.drop 307) s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨weights, ranNormalization, normalized, frame⟩ :=
    OriginalNormalizeScores.execute rest limits normalization s scores sink
  have keptHeads := retain_words frame (by decide +kernel) heads
  have keptWeights := retain_words frame (by decide +kernel) outputWeights
  obtain ⟨t, ranOutput, observed⟩ := OriginalOutput.execute
    (witnessRest (SinkPreparation.literalRest rest)) limits weights
    ⟨normalized, keptHeads, keptWeights⟩ projection
  have pieces : (Kernels.original.surfaceBody.drop 307).take 26 ++
      Kernels.original.surfaceBody.drop 333 = Kernels.original.surfaceBody.drop 307 := by
    simpa only [List.drop_drop] using List.take_append_drop 26 (Kernels.original.surfaceBody.drop 307)
  exact ⟨t, pieces ▸ ranNormalization.concat ranOutput, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalSuffix
