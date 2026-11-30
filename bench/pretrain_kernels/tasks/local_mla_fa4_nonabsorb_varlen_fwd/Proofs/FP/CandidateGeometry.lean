import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.AngleFrequency
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_fwd.Proofs.FP.CandidateTrigonometry
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ReferencePosition

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 29500
set_option maxHeartbeats 16500000

private abbrev surface := Kernels.candidate.surfaceBody
private abbrev shared := local_mla_fa4_absorb_varlen_fwd.Kernels.candidate.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_varlen_fwd.BufferBounds.bounds
private abbrev oldLimits := local_mla_fa4_absorb_varlen_fwd.BufferBounds.bounds
private abbrev slice (code : List ComputeStmt) (offset width : Nat) := (code.drop offset).take width
private abbrev names := CandidateTrigSource.names

abbrev cosine := ReferenceTrigonometry.narrow ReferenceTrigonometry.cosine
abbrev sine := ReferenceTrigonometry.narrow ReferenceTrigonometry.sine

private theorem position_source :
    ProgramCorrespondence names (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.code 128).surfaceBody (slice surface 80 4) := by
  prove_rotary_correspondence

private theorem freq_source : slice shared 84 25 = slice surface 84 25 := rfl
private theorem trig_source : slice shared 109 35 = slice surface 109 35 := rfl

private def ports : List RegionName :=
  ["candidate_vcat", "candidate_vdiv", "candidate_vpow_1", "candidate_vreciprocal",
    "candidate_vmul_7", "candidate_vmul_8", "candidate_vcat_1", "candidate_vcos",
    "candidate_vindex", "candidate_vsin", "candidate_vindex_1", "candidate_vto_copy_14",
    "candidate_vto_copy_15"]

private theorem capacity (r : RegionName) (live : r ∈ ports) : oldLimits r = limits r := by
  have checked : ports.all (fun p => decide (oldLimits p = limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r live)

attribute [local irreducible] Transfers in
private theorem freq_limits (A : Algebra Word) : Transfers A oldLimits limits (slice shared 84 25) := by
  prove_bound_transfer capacity

attribute [local irreducible] Transfers in
private theorem trig_limits (A : Algebra Word) : Transfers A oldLimits limits (slice shared 109 35) := by
  prove_bound_transfer capacity

private theorem layout :
    slice surface 80 4 ++ (slice surface 84 25 ++ slice surface 109 35) =
      slice surface 80 64 := rfl

attribute [local irreducible] Kernels.candidate relabel local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.evaluate in
theorem execute (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice surface 80 64) s t ∧
      MemoryAs t "candidate_vto_copy_14" 32 (fun _ => bf cosine) ∧
      MemoryAs t "candidate_vto_copy_15" 32 (fun _ => bf sine) := by
  let A := backend rest
  let p := local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.evaluate A 128 (relabel names.symm s)
  let a := relabel names p.val
  have position := position_source.transfer_trace A limits s p.val p.property
    (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.safe A 128 _ (sourceBounds names limits) (by decide +kernel))
  have origin : a.mem "candidate_vcat" 0 = Cell.mk .int 0 :=
    (relabel_mem names p.val "vcat" 0).trans (local_mla_fa4_te_rope_thd_absorb_fwd.ReferencePosition.Index.first A 128 (relabel names.symm s) (by decide))
  obtain ⟨b, frequency, angles⟩ := AngleFrequency.candidate rest a
  have frequencyRun : Trace A limits (slice surface 84 25) a b :=
    pin ⟨frequency.ran, trace A oldLimits limits _ (freq_limits A) _ frequency.safe⟩ freq_source
  have pos := (preserved A "candidate_vcat" 0 _ (by decide +kernel) _ _ frequencyRun.ran).trans origin
  obtain ⟨t, trig, cosWord, sinWord⟩ := CandidateTrigonometry.execute rest b pos angles
  have trigRun : Trace A limits (slice surface 109 35) b t :=
    pin ⟨trig.ran, trace A oldLimits limits _ (trig_limits A) _ trig.safe⟩ trig_source
  exact ⟨t, pin (position.concat (frequencyRun.concat trigRun)) layout, cosWord, sinWord⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_fwd.CandidateGeometry

