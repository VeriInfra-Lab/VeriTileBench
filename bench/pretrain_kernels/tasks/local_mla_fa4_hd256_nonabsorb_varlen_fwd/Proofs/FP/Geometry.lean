import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.GeometryBackend
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.ReferenceTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.SharedGeometry
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.CandidateGeometry

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Geometry

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 11000000

private abbrev limits := ProjectionPrefix.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

theorem candidate (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice Kernels.candidate.surfaceBody 80 64) s t ∧
      MemoryAs t "candidate_vto_copy_14" 32
        (fun _ => bf local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.cosine) ∧
      MemoryAs t "candidate_vto_copy_15" 32
        (fun _ => bf local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.sine) := by
  obtain ⟨t, walked, cosine, sine⟩ := local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.execute rest s
  exact ⟨t, SharedGeometry.Candidate.geometry _ _ _ walked, cosine, sine⟩

#axiomsClean candidate

private abbrev sourceBody := local_mla_fa4_nonabsorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev donorLimits := local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds
private abbrev shared := local_mla_fa4_absorb_varlen_fwd.Kernels.original.surfaceBody
private abbrev sharedBounds := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds

private theorem position_source :
    (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.code 128).surfaceBody = slice sourceBody 80 4 := rfl

private theorem frequency_source : slice shared 84 25 = slice sourceBody 84 25 := rfl
private theorem trig_source : slice shared 109 35 = slice sourceBody 109 35 := rfl

private def rotaryPorts : List RegionName :=
  ["vcat", "vdiv", "vpow_1", "vreciprocal", "vmul_7", "vmul_8", "vcat_1", "vcos",
    "vindex", "vsin", "vindex_1", "vto_copy_14", "vto_copy_15"]

private theorem rotary_capacity (r : RegionName) (occupied : r ∈ rotaryPorts) :
    sharedBounds r = donorLimits r := by
  have checked : rotaryPorts.all (fun p => decide (sharedBounds p = donorLimits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r occupied)

attribute [local irreducible] Transfers in
private theorem frequency_bounds (A : Algebra Word) : Transfers A sharedBounds donorLimits (slice shared 84 25) := by
  prove_bound_transfer rotary_capacity

attribute [local irreducible] Transfers in
private theorem trig_bounds (A : Algebra Word) : Transfers A sharedBounds donorLimits (slice shared 109 35) := by
  prove_bound_transfer rotary_capacity


open local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry (narrow cosine sine)

theorem original (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice Kernels.original.surfaceBody 80 64) s t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow sine)) := by
  let A := backend rest
  let pos := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.evaluate A 128 s
  have positions : Trace A donorLimits (slice sourceBody 80 4) s pos.val :=
    pin ⟨pos.property, local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.safe A 128 s donorLimits
      (by decide +kernel)⟩ position_source
  obtain ⟨b, frequency, angles⟩ := local_mla_fa4_absorb_varlen_fwd.AngleFrequency.reference rest pos.val
  have frequencyRun : Trace A donorLimits (slice sourceBody 84 25) pos.val b :=
    pin ⟨frequency.ran, trace A sharedBounds donorLimits _ (frequency_bounds A) _ frequency.safe⟩ frequency_source
  have origin := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.first A 128 s (by decide)
  have position := (preserved A "vcat" 0 _ (by decide +kernel) _ _ frequencyRun.ran).trans origin
  obtain ⟨t, trig, cosWords, sinWords⟩ :=
    local_mla_fa4_absorb_varlen_fwd.ReferenceTrigonometry.execute rest b position angles
  have trigRun : Trace A donorLimits (slice sourceBody 109 35) b t :=
    pin ⟨trig.ran, trace A sharedBounds donorLimits _ (trig_bounds A) _ trig.safe⟩ trig_source
  have adjacent (i a b : Nat) : slice sourceBody i a ++ slice sourceBody (i + a) b =
      slice sourceBody i (a + b) := by
    simp only [slice, List.take_add, List.drop_drop]
  have layout : slice sourceBody 80 4 ++ (slice sourceBody 84 25 ++ slice sourceBody 109 35) =
      slice sourceBody 80 64 := by
    rw [adjacent 84 25 35, adjacent 80 4 60]
  exact ⟨t, SharedGeometry.Original.geometry A s t (pin (positions.concat (frequencyRun.concat trigRun)) layout),
    cosWords, sinWords⟩

#axiomsClean original

private theorem retain {M : Algebra Word} {a b : State Word} {code : List ComputeStmt} {r : RegionName}
    {n : Nat} {words : Nat → Cell Word}
    (walk : Trace M limits code a b) (frame : code.all (avoids r) = Bool.true)
    (data : MemoryAs a r n words) : MemoryAs b r n words :=
  fun i inside => (preserved M r i code frame a b walk.ran).trans (data i inside)


theorem originalPrefix (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) limits (Kernels.original.surfaceBody.take 144) s t ∧
      ProjectionPrefix.Prepared "" t ∧
      MemoryAs t "vto_copy_14" 32 (fun _ => bf (narrow cosine)) ∧
      MemoryAs t "vto_copy_15" 32 (fun _ => bf (narrow sine)) := by
  obtain ⟨a, first, weights⟩ := ProjectionPrefix.original_prepares (GeometryBackend.startInput rest) s input
  obtain ⟨t, angles, cosWord, sinWord⟩ := original (GeometryBackend.geometricInput rest) a
  rw [GeometryBackend.agree rest] at first
  exact ⟨t, concatenate_prefix (body := Kernels.original.surfaceBody) (offset := 80) (count := 64) first angles,
    ⟨retain angles (by decide +kernel) weights.tokens, retain angles (by decide +kernel) weights.queryWeights, retain angles (by decide +kernel) weights.queryNorm, retain angles (by decide +kernel) weights.queryHeads, retain angles (by decide +kernel) weights.keyWeights, retain angles (by decide +kernel) weights.keyNorm, retain angles (by decide +kernel) weights.keyHeads, retain angles (by decide +kernel) weights.outputWeights⟩,
    cosWord, sinWord⟩

#axiomsClean originalPrefix

theorem candidatePrefix (rest : Algebra Word) (s : State Word) (input : ProjectionPrefix.Input s) :
    ∃ t, Trace (backend (GeometryBackend.geometricInput rest)) limits (Kernels.candidate.surfaceBody.take 144) s t ∧
      ProjectionPrefix.Prepared "candidate_" t ∧
      MemoryAs t "candidate_vto_copy_14" 32 (fun _ => bf (local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.cosine)) ∧
      MemoryAs t "candidate_vto_copy_15" 32 (fun _ => bf (local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry.sine)) := by
  obtain ⟨a, first, weights⟩ := ProjectionPrefix.candidate_prepares (GeometryBackend.startInput rest) s input
  obtain ⟨t, angles, cosWord, sinWord⟩ := candidate (GeometryBackend.geometricInput rest) a
  rw [GeometryBackend.agree rest] at first
  exact ⟨t, concatenate_prefix (body := Kernels.candidate.surfaceBody) (offset := 80) (count := 64) first angles,
    ⟨retain angles (by decide +kernel) weights.tokens, retain angles (by decide +kernel) weights.queryWeights, retain angles (by decide +kernel) weights.queryNorm, retain angles (by decide +kernel) weights.queryHeads, retain angles (by decide +kernel) weights.keyWeights, retain angles (by decide +kernel) weights.keyNorm, retain angles (by decide +kernel) weights.keyHeads, retain angles (by decide +kernel) weights.outputWeights⟩,
    cosWord, sinWord⟩

#axiomsClean candidatePrefix

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Geometry
