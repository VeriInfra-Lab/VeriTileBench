import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Projection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Mask
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.ProjectedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.ProjectedKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.KeyHeads
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Rotary
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Heads
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSource.Attention
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.ReferenceSuffix
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf nan16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Prepared Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open ReferenceSource (slice donorBody targetBody former limits names join transfer)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 19500000

private abbrev shared := local_mla_fa4_absorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev sharedBounds := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds

private theorem position_source :
    (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.code 128).surfaceBody = slice targetBody 80 4 := rfl

private theorem frequency_source : slice shared 84 25 = slice targetBody 84 25 := rfl
private theorem trig_source : slice shared 109 35 = slice targetBody 109 35 := rfl

private def rotaryPorts : List RegionName :=
  ["vcat", "vdiv", "vpow_1", "vreciprocal", "vmul_7", "vmul_8", "vcat_1", "vcos",
    "vindex", "vsin", "vindex_1", "vto_copy_14", "vto_copy_15"]

private theorem rotary_capacity (r : RegionName) (occupied : r ∈ rotaryPorts) :
    sharedBounds r = limits r := by
  have checked : rotaryPorts.all (fun p => decide (sharedBounds p = limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r occupied)

attribute [local irreducible] Transfers in
private theorem frequency_bounds (A : Algebra Word) : Transfers A sharedBounds limits (slice shared 84 25) := by
  prove_bound_transfer rotary_capacity

attribute [local irreducible] Transfers in
private theorem trig_bounds (A : Algebra Word) : Transfers A sharedBounds limits (slice shared 109 35) := by
  prove_bound_transfer rotary_capacity

private theorem at_source {s : State Word} (input : Inputs s) : Inputs (relabel names.symm s) :=
  ⟨source_memory (names := names) rfl input.input,
    source_memory (names := names) rfl input.queryProjection,
    source_memory (names := names) rfl input.queryGain,
    source_memory (names := names) rfl input.queryHeads,
    source_memory (names := names) rfl input.keyProjection,
    source_memory (names := names) rfl input.keyGain,
    source_memory (names := names) rfl input.keyHeads,
    source_memory (names := names) rfl input.outputWeight⟩

private theorem prepared {A : Algebra Word} {s t : State Word} {code : List ComputeStmt}
    (ran : Trace A limits code (relabel names s) t) (data : Prepared "" s)
    (frame : (["input0", "vto_copy", "vto_copy_1", "vto_copy_2", "vto_copy_3", "vto_copy_4",
      "vto_copy_5", "vto_copy_6"] : List RegionName).all (fun r => code.all (avoids r)) = Bool.true) :
    Prepared "" (relabel names.symm t) :=
  ⟨source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.input)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.queryProjection)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.queryGain)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.queryHeads)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.keyProjection)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.keyGain)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.keyHeads)),
    source_memory (names := names) rfl (keep ran (List.all_eq_true.mp frame _ (by decide)) (target_memory (names := names) rfl data.outputWeight))⟩

private theorem donorBody_layout :
    slice donorBody 157 38 ++ (slice donorBody 195 57 ++ (slice donorBody 252 49 ++ (slice donorBody 301 8 ++ (slice donorBody 309 70 ++ (slice donorBody 379 24 ++ (slice donorBody 403 37)))))) =
    donorBody.drop 157 := rfl

private theorem targetBody_layout :
    slice targetBody 144 38 ++ (slice targetBody 182 57 ++ (slice targetBody 239 49 ++ (slice targetBody 288 8 ++ (slice targetBody 296 70 ++ (slice targetBody 366 24 ++ (slice targetBody 390 37)))))) =
    targetBody.drop 144 := rfl

attribute [local irreducible] Kernels.original relabel in
theorem execute (rest : Algebra Word) (s : State Word) (input : Inputs s) :
    ∃ t, Trace (backend rest) limits targetBody s t ∧ t.mem "out" 0 = bf nan16 := by
  let A := backend rest
  let base := local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile (withSincos rest)
  obtain ⟨a, raw, fields⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun.reference base Bool.false (relabel names.symm s) (at_source input)
  let projected := relabel names a
  have projection := ReferenceSource.Projection.transport A s a raw
  let pos := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.evaluate A 128 projected
  have positions : Trace A limits (slice targetBody 80 4) projected pos.val :=
    pin ⟨pos.property, local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.safe A 128 projected limits (by decide +kernel)⟩ position_source
  obtain ⟨b, frequency, angles⟩ := local_mla_fa4_absorb_varlen_fwd.AngleFrequency.reference rest pos.val
  have frequencyRun : Trace A limits (slice targetBody 84 25) pos.val b :=
    pin ⟨frequency.ran, trace A sharedBounds limits _ (frequency_bounds A) _ frequency.safe⟩ frequency_source
  have origin := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.first A 128 projected (by decide)
  have position := (preserved A "vcat" 0 _ (by decide +kernel) _ _ frequencyRun.ran).trans origin
  obtain ⟨c, trig, cosine, sine⟩ := local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry.execute rest b position angles
  have trigRun : Trace A limits (slice targetBody 109 35) b c :=
    pin ⟨trig.ran, trace A sharedBounds limits _ (trig_bounds A) _ trig.safe⟩ trig_source
  have branches := positions.concat (frequencyRun.concat trigRun)
  obtain ⟨t, ran, word⟩ := ReferenceSuffix.execute rest (relabel names.symm c)
    (prepared branches fields (by decide +kernel))
    (source_memory (names := names) rfl cosine) (source_memory (names := names) rfl sine)
  have bound : Transfers A former (sourceBounds names limits) (donorBody.drop 157) := by
    rw [← donorBody_layout]
    exact append (ReferenceSource.Mask.bounded A) (append (ReferenceSource.ProjectedQuery.bounded A) (append (ReferenceSource.ProjectedKey.bounded A) (append (ReferenceSource.KeyHeads.bounded A) (append (ReferenceSource.Rotary.bounded A) (append (ReferenceSource.Heads.bounded A) ((ReferenceSource.Attention.bounded A)))))))
  have source : ProgramCorrespondence names (donorBody.drop 157) (targetBody.drop 144) := by
    rw [← donorBody_layout, ← targetBody_layout]
    exact join ReferenceSource.Mask.correspondence (join ReferenceSource.ProjectedQuery.correspondence (join ReferenceSource.ProjectedKey.correspondence (join ReferenceSource.KeyHeads.correspondence (join ReferenceSource.Rotary.correspondence (join ReferenceSource.Heads.correspondence (ReferenceSource.Attention.correspondence))))))
  have middle := concatenate_prefix (body := targetBody) (offset := 80) (count := 4) projection positions
  have middle := concatenate_prefix (body := targetBody) (offset := 84) (count := 25) middle frequencyRun
  have before := concatenate_prefix (body := targetBody) (offset := 109) (count := 35) middle trigRun
  exact ⟨relabel names t, concatenate_tail (body := targetBody) (offset := 144) before
    (transfer A _ _ c t source bound ran), (relabel_mem names t "out" 0).trans word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.ReferenceExecution
