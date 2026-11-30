import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceSource
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.ReferenceSink
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferencePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf oldCausalWord sixteen16 one16 queryWord keyWord)
open VeriTile.Triton.FP.HD256NonAbsorbScore
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceOutput (backend normalization_backend)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.SinkLogits (negativeInf16)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix covered)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000

private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.original.surfaceBody
private abbrev body := Kernels.original.surfaceBody
private abbrev former := ProjectionPrefix.bounds
private abbrev limits := WitnessInput.bounds

private theorem exact_prefix :
    donor.take 80 =
      (original0.surfaceBody ++ (original1.surfaceBody ++ (original2.surfaceBody ++
        (original3.surfaceBody ++ (original4.surfaceBody ++ (original5.surfaceBody ++
          (original6.surfaceBody ++ (original7.surfaceBody ++ (original8.surfaceBody ++ original9.surfaceBody))))))))) ++
        (original10.surfaceBody ++ (original11.surfaceBody ++ (original12.surfaceBody ++
          (original13.surfaceBody ++ (original14.surfaceBody ++ original15.surfaceBody))))) := by
  rw [local_mla_fa4_hd256_nonabsorb_sink_fwd.SourcePrefix.original_prefix]
  rfl

private theorem preparation_caps :
    ∀ r n, (r,n) ∈ originalProjectionPorts → n ≤ former r := covered (by decide +kernel)

private theorem cast_caps :
    ∀ r n, (r,n) ∈ originalCastPorts → n ≤ former r := covered (by decide +kernel)

private theorem sink_frame : (body.take 80).all (avoids "parameter7") = Bool.true := by decide +kernel

structure Prepared (s : State Word) : Prop where
  values : MemoryAs s "input0" 131072 (fun i => bf (tokens i))
  queryWeights : MemoryAs s "vto_copy" 131072
    (fun i => bf (if i % 512 = 0 then sixteen16 else plus16))
  queryNorm : MemoryAs s "vto_copy_1" 256 (fun _ => bf one16)
  queryHeads : MemoryAs s "vto_copy_2" 524288
    (fun i => bf (if i / 256 % 256 = 0 ∧ i % 256 = 0 then queryWord else plus16))
  keyWeights : MemoryAs s "vto_copy_3" 163840
    (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16))
  keyNorm : MemoryAs s "vto_copy_4" 256 (fun _ => bf one16)
  keyHeads : MemoryAs s "vto_copy_5" 917504
    (fun i => bf (if i / 256 % 448 = 0 ∧ i % 256 = 0 then keyWord else plus16))
  outputWeights : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16)

private theorem keep_all :
    (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
      "vto_copy_5", "vto_copy_6"] : List RegionName).all
      (fun r => ((body.drop 80).take 19).all (avoids r)) = Bool.true := by decide +kernel

private theorem retain {s t : State Word} {r : RegionName} {n : Nat} {f : Nat → Cell Word} {M : Algebra Word}
    (ran : Trace M limits ((body.drop 80).take 19) s t)
    (member : r ∈ (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
      "vto_copy_5", "vto_copy_6"] : List RegionName)) (word : MemoryAs s r n f) : MemoryAs t r n f :=
  fun i live => (preserved M r i _ (List.all_eq_true.mp keep_all r member) s t ran.ran).trans (word i live)

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend rest) limits (body.take 99) s t ∧ Prepared t ∧
      MemoryAs t "vto_copy_18" 8 (fun _ => bf negativeInf16) ∧
      MemoryAs t "vmasked_fill" 32768 (fun i => bf (oldCausalWord i)) := by
  let cfg := SinkPreparation.literalRest (withBf16Sums rest)
  obtain ⟨a, projection, tokens, queryBias, keyBias, qHead, kWeight, kHead, outWeight, qWeight⟩ :=
    original_projection_prefix cfg former preparation_caps s
      input.tokens input.queryProjection input.queryBias input.queryHeads input.keyProjection
      input.keyBias input.keyHeads input.outputWeights
  obtain ⟨b, casts, data, v0, v1, v2, v3, v4, v5, v6⟩ :=
    original_casts cfg former cast_caps a tokens queryBias keyBias qHead kWeight kHead outWeight qWeight
  have first : Trace (SinkPreparation.model (withBf16Sums rest)) former (donor.take 80) s b :=
    exact_prefix ▸ (projection.concat casts)
  have at80 := ReferenceSource.initial (backend rest) s b (normalization_backend rest ▸ first)
  have raw : MemoryAs b "parameter7" 8 (fun _ => fp negativeInfinity) := fun i live =>
    (preserved _ "parameter7" i _ sink_frame s b at80.ran).trans (input.sinkLogits i live)
  obtain ⟨t, ran, sink, mask⟩ := ReferenceSink.execute rest b raw
  exact ⟨t, concatenate_prefix (body := body) at80 ran,
    ⟨retain ran (by decide) data, retain ran (by decide) v0, retain ran (by decide) v1,
     retain ran (by decide) v2, retain ran (by decide) v3, retain ran (by decide) v4,
     retain ran (by decide) v5, retain ran (by decide) v6⟩, sink, mask⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_dsink.ReferencePrefix
