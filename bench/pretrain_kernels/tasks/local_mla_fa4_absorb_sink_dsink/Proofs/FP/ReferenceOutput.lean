import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp model witnessRest MemoryAs)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionRest)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000

private abbrev surface := SourceLayout.original
private abbrev limits := BufferBounds.bounds
abbrev primitive (rest : Algebra Word) := projectionRest (witnessRest (SinkPreparation.literalRest rest))
abbrev backend (rest : Algebra Word) := model (withBf16Sums (primitive rest))

theorem normalization_backend (rest : Algebra Word) :
    SinkPreparation.model (withBf16Sums rest) = backend rest := rfl

private theorem partition :
    (surface.drop 307).take 21 ++ ((surface.drop 328).take 8 ++ ((surface.drop 336).take 4 ++
      ((surface.drop 340).take 5 ++ ((surface.drop 345).take 5 ++ surface.drop 350)))) =
      surface.drop 307 := rfl

#axiomsClean normalization_backend
#axiomsClean partition

attribute [local irreducible] Kernels.original ReferenceGradientReadback.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sinks : MemoryAs s "vto_copy_18" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    ∃ t, Trace (backend rest) limits (surface.drop 307) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let p := primitive rest
  let m := withBf16Sums p
  obtain ⟨n, probabilities, words⟩ := ReferenceProbabilities.execute (withBf16Sums rest) s scores sinks
  rw [normalization_backend] at probabilities
  obtain ⟨a, projection⟩ := ReferenceGradientProjection.execute m n
  obtain ⟨b, dot⟩ := ReferenceGradientDot.execute m a
  let c := (ReferenceGradientReadback.evaluate m 264192 .expand b).val
  let d := (ReferenceGradientReadback.evaluate m 264192 .widen c).val
  have expand := ReferenceGradientReadback.execute m .expand b
  have widen := ReferenceGradientReadback.execute m .widen c
  have middle : Trace (backend rest) limits
      ((surface.drop 328).take 8 ++ ((surface.drop 336).take 4 ++
        ((surface.drop 340).take 5 ++ (surface.drop 345).take 5))) n d :=
    projection.concat (dot.concat (expand.concat widen))
  have nan : d.mem "vsoftmax" 128 = fp (FP.Value.qNaN .fp32) :=
    (preserved (backend rest) "vsoftmax" 128 _ (by decide +kernel) n d middle.ran).trans
      (words 128 (by decide))
  obtain ⟨t, final, word⟩ := ReferenceGradient.execute p d nan
  exact ⟨t, partition ▸ probabilities.concat (projection.concat (dot.concat (expand.concat (widen.concat final)))), word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput

