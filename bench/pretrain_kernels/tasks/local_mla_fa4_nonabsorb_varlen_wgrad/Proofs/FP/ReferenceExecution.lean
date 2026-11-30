import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferencePositionAndMask
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceKeyCastSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceAttentionSource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.ReferenceFinal

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp nan16 oldCausalWord)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs Prepared)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend cosine sine)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 34500
set_option maxHeartbeats 2800000

private abbrev bounds := BufferBounds.bounds
private abbrev body := Kernels.original.surfaceBody
private abbrev chunk (start count : Nat) := (body.drop start).take count
private abbrev names := ReferenceAttentionSource.names

attribute [local irreducible] relabel Kernels.original in
theorem attention (rest : Algebra Word) (s : State Word)
    (prep : Prepared "" (relabel names.symm s)) (cosine sine : Nat → FP.Value .bf16)
    (cosines : MemoryAs s "vto_copy_14" 32 (fun i => bf (cosine i)))
    (sines : MemoryAs s "vto_copy_15" 32 (fun i => bf (sine i)))
    (cf : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sf : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (backend rest) bounds (chunk 182 229) s t ∧
      t.mem "vsoftmax" 0 = fp VeriTile.Triton.FP.FA4MLA.nan32 := by
  let M := backend rest
  have cosPort : names.regions "vto_copy_17" = "vto_copy_14" := by decide +kernel
  have sinPort : names.regions "vto_copy_18" = "vto_copy_15" := by decide +kernel
  have maskPort : names.regions "vwhere" = "vwhere" := by decide +kernel
  obtain ⟨t, run, nan⟩ := ReferenceAttention.execute rest (relabel names.symm s) prep cosine sine
    (source_memory (names := names) cosPort cosines)
    (source_memory (names := names) sinPort sines) cf sf
    (source_memory (names := names) maskPort mask)
  have before : Trace M ReferenceAttentionSource.former
      (ReferenceAttentionSource.slice ReferenceAttentionSource.donor 195 229) (relabel names.symm s) t := run
  have softmaxPort : names.regions "vsoftmax" = "vsoftmax" := by decide +kernel
  have read := relabel_mem names t "vsoftmax" 0
  rw [softmaxPort] at read
  exact ⟨relabel names t, ReferenceAttentionSource.execute M s t before, read.trans nan⟩

attribute [local irreducible] relabel Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) bounds body s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨a, enter, prep, output⟩ := ReferenceProjection.execute rest s input
  obtain ⟨b, rotation, ready⟩ := ReferencePositionAndMask.execute rest a prep.keyHeads
  have keyPort : names.regions "vto_copy_5" = "vto_copy_18" := by decide +kernel
  have packed : Prepared "" (relabel names.symm b) :=
    ⟨source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.input),
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.queryProjection),
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.queryGain),
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.queryHeads),
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.keyProjection),
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) prep.keyGain),
      source_memory (names := names) keyPort ready.keyHeads,
      source_memory (names := names) (by decide +kernel) (keep rotation (by decide +kernel) output)⟩
  obtain ⟨c, normalize, nan⟩ := attention rest b packed
    (fun _ => FP.cast .bf16 .ieeeValue (cosine zero32)) (fun _ => FP.cast .bf16 .ieeeValue (sine zero32))
    ready.cosines ready.sines
    (fun _ _ => local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.cosine_finite (q := 0) (by decide +kernel))
    (fun _ _ => local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.sine_finite (q := 0) (by decide +kernel))
    ready.mask
  obtain ⟨t, gradients, word⟩ := ReferenceFinal.execute rest c nan
  have through := concatenate_prefix (body := body) (offset := 75) (count := 107) enter rotation
  have through := concatenate_prefix (body := body) (offset := 182) (count := 229) through normalize
  exact ⟨t, concatenate_tail (body := body) (offset := 411) through gradients, word⟩

private theorem guarded_layout : chunk 177 5 ++ (chunk 182 229 ++ body.drop 411) = body.drop 177 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem after_guard (rest : Algebra Word) (s : State Word) (prep : ReferenceCastWords.KeyPending s)
    (outWeight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16))
    (cosine sine : Nat → FP.Value .bf16)
    (cosines : MemoryAs s "vto_copy_14" 32 (fun i => bf (cosine i)))
    (sines : MemoryAs s "vto_copy_15" 32 (fun i => bf (sine i)))
    (cf : ∀ i < 32, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sf : ∀ i < 32, ∃ sign magnitude, (sine i).decode = .finite sign magnitude)
    (mask : MemoryAs s "vwhere" 128 (fun i => bf (oldCausalWord i))) :
    ∃ t, Trace (backend rest) bounds (body.drop 177) s t ∧ t.mem "out" 0 = bf nan16 := by
  let M := backend rest
  let n := ReferenceKeyCastSource.names
  have keyAddr : n.regions "vmul_5" = "vmul_5" := by decide +kernel
  obtain ⟨a, key, words⟩ := ReferenceCastWords.key_cast rest (relabel n.symm s)
    (source_memory (names := n) keyAddr prep.keyHeads)
  let b := relabel n a
  have cast := ReferenceKeyCastSource.Slice.execute M s a key
  have keyPort : n.regions "vto_copy_5" = "vto_copy_18" := by decide +kernel
  have useKey : names.regions "vto_copy_5" = "vto_copy_18" := by decide +kernel
  have packed : Prepared "" (relabel names.symm b) :=
    ⟨source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.input),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.queryProjection),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.queryGain),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.queryHeads),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.keyProjection),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) prep.keyGain),
      source_memory (names := names) useKey (target_memory (names := n) keyPort words),
      source_memory (names := names) (by decide +kernel) (keep cast (by decide +kernel) outWeight)⟩
  obtain ⟨c, normalize, nan⟩ := attention rest b packed cosine sine
    (keep cast (by decide +kernel) cosines) (keep cast (by decide +kernel) sines) cf sf
    (keep cast (by decide +kernel) mask)
  obtain ⟨t, gradients, word⟩ := ReferenceFinal.execute rest c nan
  exact ⟨t, pin (cast.concat (normalize.concat gradients)) guarded_layout, word⟩

#axiomsClean after_guard
#axiomsClean attention
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceExecution
