import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.ProjectedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.ProjectedKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Concat
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Score
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Logits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSource.Value
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp nan16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_absorb_fwd.ProjectionPrelude (Inputs Prepared)
open local_mla_fa4_absorb_fwd.NormalizationWords (keyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open TrigonometricProfile (backend primitive withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferenceSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 18500000

private theorem read_prepared {s : State Word} (loaded : Prepared "" s) :
    Prepared "" (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) loaded.tokens,
    source_memory (names := names) (by decide +kernel) loaded.queryWeight,
    source_memory (names := names) (by decide +kernel) loaded.queryGain,
    source_memory (names := names) (by decide +kernel) loaded.queryHeads,
    source_memory (names := names) (by decide +kernel) loaded.keyWeight,
    source_memory (names := names) (by decide +kernel) loaded.keyGain,
    source_memory (names := names) (by decide +kernel) loaded.keyHeads,
    source_memory (names := names) (by decide +kernel) loaded.outputWeight⟩

private theorem projection_inputs {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) (by decide +kernel) input.wq,
    source_memory (names := names) (by decide +kernel) input.gq,
    source_memory (names := names) (by decide +kernel) input.projQ,
    source_memory (names := names) (by decide +kernel) input.wk,
    source_memory (names := names) (by decide +kernel) input.gk,
    source_memory (names := names) (by decide +kernel) input.projK,
    source_memory (names := names) (by decide +kernel) input.wo,
    source_memory (names := names) (by decide +kernel) input.tokens⟩

private theorem position_source :
    (ReferencePosition.Index.code 128).surfaceBody = slice targetBody 80 4 := rfl

private theorem donor_layout :
    slice donorBody 157 38 ++ (slice donorBody 195 57 ++ (slice donorBody 252 57 ++ (slice donorBody 309 70 ++ (slice donorBody 379 10 ++ (slice donorBody 389 4 ++ (slice donorBody 393 26 ++ (slice donorBody 419 21))))))) = donorBody.drop 157 := rfl

private theorem target_layout :
    slice targetBody 144 38 ++ (slice targetBody 182 57 ++ (slice targetBody 239 57 ++ (slice targetBody 296 70 ++ (slice targetBody 366 10 ++ (slice targetBody 376 4 ++ (slice targetBody 380 26 ++ (slice targetBody 406 21))))))) = targetBody.drop 144 := rfl

private theorem first_angle (i : Nat) : ReferenceAnglesRun.firstRow Bool.false i = zero32 := rfl

attribute [local irreducible] Kernels.original relabel in
private theorem front (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 144) s t ∧
      Prepared "" t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (ReferenceTrigonometry.narrow ReferenceTrigonometry.cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (ReferenceTrigonometry.narrow ReferenceTrigonometry.sine)) := by
  let M := backend rest
  obtain ⟨u, rawP, data⟩ := ProjectionRun.original Bool.false (withSincos rest)
    (relabel names.symm s) (projection_inputs input)
  let a := relabel names u
  have projection := ReferenceSource.Projection.transport M s u rawP
  let p := ReferencePosition.Index.evaluate M 128 a
  have posRun : Trace M limits (slice targetBody 80 4) a p.val :=
    pin ⟨p.property, ReferencePosition.Index.safe M 128 a limits (by decide +kernel)⟩ position_source
  have initialPos := ReferencePosition.Index.first M 128 a (by decide)
  obtain ⟨b, freq, firstRow⟩ := AngleFrequency.reference rest p.val
  have pos := (preserved M "vcat" 0 _ (by decide +kernel) _ _ freq.ran).trans initialPos
  obtain ⟨c, trig, cosWord, sinWord⟩ := ReferenceTrigonometry.execute rest b pos firstRow
  have afterProjection := posRun.concat (freq.concat trig)
  have coefficients : Prepared "" c :=
    ⟨keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.tokens),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.queryWeight),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.queryGain),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.queryHeads),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.keyWeight),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.keyGain),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.keyHeads),
      keep afterProjection (by decide +kernel) (target_memory (names := names) (by decide +kernel) data.outputWeight)⟩
  have at84 := concatenate_prefix (body := targetBody) (offset := 80) (count := 4) projection posRun
  have at109 := concatenate_prefix (body := targetBody) (offset := 84) (count := 25) at84 freq
  have at144 := concatenate_prefix (body := targetBody) (offset := 109) (count := 35) at109 trig
  exact ⟨c, at144, coefficients, cosWord, sinWord⟩

private theorem donor_normalize_layout :
    slice donorBody 157 38 ++ (slice donorBody 195 57 ++ (slice donorBody 252 57 ++ (slice donorBody 309 70 ++ (slice donorBody 379 10 ++ (slice donorBody 389 4 ++ (slice donorBody 393 26)))))) = slice donorBody 157 262 := rfl

private theorem target_normalize_layout :
    slice targetBody 144 38 ++ (slice targetBody 182 57 ++ (slice targetBody 239 57 ++ (slice targetBody 296 70 ++ (slice targetBody 366 10 ++ (slice targetBody 376 4 ++ (slice targetBody 380 26)))))) = slice targetBody 144 262 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem normalize (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 406) s t ∧
      MemoryAs t "vsoftmax" 128 (fun _ => fp nan32) := by
  let M := backend rest
  obtain ⟨a, before, coefficients, cosWord, sinWord⟩ := front rest s input
  obtain ⟨v, donor, words⟩ := ReferenceSuffix.normalize rest (relabel names.symm a) divisor (read_prepared coefficients)
    (fun i hi => by
      simpa only [first_angle] using
        (source_memory (names := names) (source := "vto_copy_17") rfl cosWord i hi))
    (fun i hi => by
      simpa only [first_angle] using
        (source_memory (names := names) (source := "vto_copy_18") rfl sinWord i hi))
  have binding : ProgramCorrespondence names (slice donorBody 157 262) (slice targetBody 144 262) := by
    rw [← donor_normalize_layout, ← target_normalize_layout]
    exact (join ReferenceSource.Mask.correspondence (join ReferenceSource.ProjectedQuery.correspondence (join ReferenceSource.ProjectedKey.correspondence (join ReferenceSource.Rotary.correspondence (join ReferenceSource.Concat.correspondence (join ReferenceSource.Score.correspondence ReferenceSource.Logits.correspondence))))))
  have caps : Transfers M former (sourceBounds names limits) (slice donorBody 157 262) := by
    rw [← donor_normalize_layout]
    exact (append (ReferenceSource.Mask.bounded M) (append (ReferenceSource.ProjectedQuery.bounded M) (append (ReferenceSource.ProjectedKey.bounded M) (append (ReferenceSource.Rotary.bounded M) (append (ReferenceSource.Concat.bounded M) (append (ReferenceSource.Score.bounded M) (ReferenceSource.Logits.bounded M)))))))
  exact ⟨relabel names v, concatenate_prefix (body := targetBody) (offset := 144) (count := 262)
    before (transfer M _ _ a v binding caps donor),
    target_memory (names := names) (by decide +kernel) words.probabilities⟩

#axiomsClean normalize

private theorem convert_donor :
    (ReferenceValue.Convert.code 131072).surfaceBody = slice donorBody 419 5 :=
  ReferenceValue.Convert.source Bool.false

private theorem convert_binding :
    ProgramCorrespondence names (slice donorBody 419 5) (slice targetBody 406 5) := by
  prove_gradient_correspondence

attribute [local irreducible] Transfers in
private theorem convert_bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donorBody 419 5) := by
  prove_bound_transfer ReferenceSource.capacity

attribute [local irreducible] Kernels.original relabel ReferenceValue.Convert.evaluate in
theorem first_probability (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits (targetBody.take 411) s t ∧
      t.mem "vto_copy_23" 0 = bf nan16 ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let M := backend rest
  let m := primitive rest
  obtain ⟨a, before, weights⟩ := normalize rest s divisor input
  let p := relabel names.symm a
  let q := ReferenceValue.Convert.evaluate m 131072 p
  have checked : Trace M former (slice donorBody 419 5) p q.val :=
    pin ⟨q.property, ReferenceValue.Convert.safe m 131072 p former
      (by decide +kernel) (by decide) (by decide +kernel)⟩ convert_donor
  have lowered := transfer M _ _ a q.val convert_binding (convert_bounded M) checked
  have value : p.mem "vsoftmax" 0 = fp nan32 :=
    (relabel_mem names.symm a "vsoftmax" 0).trans (weights 0 (by decide))
  have first := ReferenceValue.Convert.readback m 131072 p (by decide) value
  exact ⟨relabel names q.val, concatenate_prefix (body := targetBody) (offset := 406) (count := 5)
    before lowered, (relabel_mem names q.val "vto_copy_25" 0).trans first,
    (preserved M "vsoftmax" 0 _ (by decide +kernel) _ _ lowered.ran).trans
      (weights 0 (by decide))⟩

#axiomsClean first_probability

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word)
    (divisor : (backend rest).literal (some .fp32) .real 512.0 = store32 keyWidth)
    (input : Inputs s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf nan16 := by
  let M := backend rest
  obtain ⟨c, at144, coefficients, cosWord, sinWord⟩ := front rest s input
  obtain ⟨v, donor, word⟩ := ReferenceSuffix.execute rest (relabel names.symm c) divisor (read_prepared coefficients)
    (fun i hi => by
      simpa only [first_angle] using
        (source_memory (names := names) (source := "vto_copy_17") rfl cosWord i hi))
    (fun i hi => by
      simpa only [first_angle] using
        (source_memory (names := names) (source := "vto_copy_18") rfl sinWord i hi))
  have binding : ProgramCorrespondence names (donorBody.drop 157) (targetBody.drop 144) := by
    rw [← donor_layout, ← target_layout]
    exact (join ReferenceSource.Mask.correspondence (join ReferenceSource.ProjectedQuery.correspondence (join ReferenceSource.ProjectedKey.correspondence (join ReferenceSource.Rotary.correspondence (join ReferenceSource.Concat.correspondence (join ReferenceSource.Score.correspondence (join ReferenceSource.Logits.correspondence ReferenceSource.Value.correspondence)))))))
  have caps : Transfers M former (sourceBounds names limits) (donorBody.drop 157) := by
    rw [← donor_layout]
    exact (append (ReferenceSource.Mask.bounded M) (append (ReferenceSource.ProjectedQuery.bounded M) (append (ReferenceSource.ProjectedKey.bounded M) (append (ReferenceSource.Rotary.bounded M) (append (ReferenceSource.Concat.bounded M) (append (ReferenceSource.Score.bounded M) (append (ReferenceSource.Logits.bounded M) (ReferenceSource.Value.bounded M))))))))
  exact ⟨relabel names v, concatenate_tail (body := targetBody) (offset := 144) at144
    (transfer M _ _ c v binding caps donor), (relabel_mem names v "out" 0).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_fwd.ReferenceExecution
