import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceGradientDot
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceOutput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceTail

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf)
open VeriTile.Triton.FP.FA4MLA (positiveInf16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink
open ReferenceOutput (backend primitive normalization_backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000
attribute [local irreducible] Transfers

private abbrev former := BufferBounds.bounds
private abbrev limits := WitnessInput.bounds
private abbrev surface := Kernels.original.surfaceBody
private abbrev actual (start count : Nat) := (surface.drop start).take count
private abbrev donor (start count : Nat) := (SourceLayout.original.drop start).take count

private def ports : List RegionName :=
  ["vadd_6", "vto_copy_18", "vcat_4", "vto_copy_23", "vsoftmax", "vbmm_2", "vslice_backward",
    "vto_copy_25", "vsoftmax_backward_data", "vto_copy_26", "vsum_1", "out"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = limits r := by
  have checked : ports.all (fun p => decide (former p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem normalization_source : donor 307 21 = actual 307 21 := rfl
private theorem expand_source : donor 340 5 = actual 340 5 := rfl
private theorem widen_source : donor 345 5 = actual 345 5 := rfl
private theorem derivative_source : SourceLayout.original.drop 350 = surface.drop 350 := rfl

private theorem normalization (M : Algebra Word) : Transfers M former limits (donor 307 21) := by
  prove_bound_transfer capacity

private theorem expand_caps (M : Algebra Word) : Transfers M former limits (donor 340 5) := by
  prove_bound_transfer capacity

private theorem widen_caps (M : Algebra Word) : Transfers M former limits (donor 345 5) := by
  prove_bound_transfer capacity

private theorem derivative (M : Algebra Word) : Transfers M former limits (SourceLayout.original.drop 350) := by
  prove_bound_transfer capacity

private theorem carry {M : Algebra Word} {s t : State Word} {code target : List ComputeStmt}
    (checked : Trace M former code s t) (caps : Transfers M former limits code)
    (source : code = target) : Trace M limits target s t :=
  source ▸ (⟨checked.ran, trace M former limits code caps s checked.safe⟩ : Trace M limits code s t)

private theorem prefix_layout :
    actual 328 8 ++ (actual 336 4 ++ (actual 340 5 ++ actual 345 5)) = actual 328 22 := rfl

private theorem layout :
    actual 307 21 ++ (actual 328 22 ++ surface.drop 350) = surface.drop 307 := rfl

attribute [local irreducible] Kernels.original ReferenceGradientReadback.evaluate in
theorem execute (rest : Algebra Word) (s : State Word)
    (scores : MemoryAs s "vadd_6" 262144 (fun _ => bf positiveInf16))
    (sink : MemoryAs s "vto_copy_18" 8 (fun _ => bf negativeInf16)) :
    ∃ t, Trace (backend rest) limits (surface.drop 307) s t ∧ t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  let primitiveModel := primitive rest
  let gradientModel := withBf16Sums primitiveModel
  obtain ⟨n, before, probabilities⟩ := ReferenceProbabilities.execute (withBf16Sums rest) s scores sink
  have normalized := carry (normalization_backend rest ▸ before) (normalization (backend rest)) normalization_source
  obtain ⟨a, projection⟩ := ReferenceGradientProjection.execute gradientModel n
  obtain ⟨b, dot⟩ := ReferenceGradientDot.execute gradientModel a
  let c := (ReferenceGradientReadback.evaluate gradientModel 264192 .expand b).val
  let d := (ReferenceGradientReadback.evaluate gradientModel 264192 .widen c).val
  have expanded : Trace (backend rest) limits (actual 340 5) b c :=
    carry (ReferenceGradientReadback.execute gradientModel .expand b) (expand_caps _) expand_source
  have widened : Trace (backend rest) limits (actual 345 5) c d :=
    carry (ReferenceGradientReadback.execute gradientModel .widen c) (widen_caps _) widen_source
  have middle : Trace (backend rest) limits (actual 328 22) n d :=
    prefix_layout ▸ (projection.concat (dot.concat (expanded.concat widened)))
  have nan : d.mem "vsoftmax" 128 = fp (FP.Value.qNaN .fp32) :=
    (preserved (backend rest) "vsoftmax" 128 _ (by decide +kernel) n d middle.ran).trans
      (probabilities 128 (by decide))
  obtain ⟨t, final, value⟩ := ReferenceGradient.execute primitiveModel d nan
  have observed := carry final (derivative (backend rest)) derivative_source
  exact ⟨t, layout ▸ normalized.concat (middle.concat observed), value⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferenceTail
