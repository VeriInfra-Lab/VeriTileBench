import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeightCasts
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceAngleMask

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferencePrepared

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids)
open local_mla_fa4_absorb_fwd

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000

private abbrev code := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds

abbrev KeyHeads (s : State Word) :=
  MemoryAs s "vto_copy_18" 1048576
    (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16))

abbrev OutputWeight (s : State Word) := MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

structure Ready (s : State Word) : Prop where
  weights : ReferenceWeights.Prepared s
  outputWeight : OutputWeight s
  keyHeads : KeyHeads s
  cosine : ReferenceAngleMask.Cosines s
  sine : ReferenceAngleMask.Sines s
  mask : ReferenceAngleMask.Mask s

private theorem layout :
    code.take 70 ++ ((code.drop 70).take 5 ++ ((code.drop 75).take 102 ++ (code.drop 177).take 5)) =
      code.take 182 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (code.take 182) s t ∧ Ready t := by
  obtain ⟨a, seed, data⟩ := ReferenceWeights.execute rest s input
  obtain ⟨b, castOutput, output⟩ := ReferenceWeightCasts.output rest a data.rawOutput
  obtain ⟨c, prepare, cos, sin, mask⟩ := ReferenceAngleMask.execute rest b
  have carried := keep (castOutput.concat prepare) (by decide +kernel) data.rawKey
  obtain ⟨t, castKey, keys⟩ := ReferenceWeightCasts.key rest c carried
  have tail := castOutput.concat (prepare.concat castKey)
  have dataFinal : ReferenceWeights.Prepared t :=
    ⟨keep tail (by decide +kernel) data.tokens, keep tail (by decide +kernel) data.queryWeight,
      keep tail (by decide +kernel) data.queryGain, keep tail (by decide +kernel) data.queryHeads,
      keep tail (by decide +kernel) data.keyWeight, keep tail (by decide +kernel) data.keyGain,
      keep castKey (by decide +kernel) carried, keep tail (by decide +kernel) data.rawOutput⟩
  exact ⟨t, pin (seed.concat tail) layout, ⟨dataFinal,
    keep (prepare.concat castKey) (by decide +kernel) output, keys,
    keep castKey (by decide +kernel) cos, keep castKey (by decide +kernel) sin,
    keep castKey (by decide +kernel) mask⟩⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferencePrepared
