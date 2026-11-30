import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ProjectionRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyLatent
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyNormWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryNorm
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.ProjectionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (MemoryAs bf fp model tokens sixteen16 sixteen32 one16 initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ProjectionRun (Prepared)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
attribute [local irreducible] Transfers

private abbrev bounds := BufferBounds.bounds
private abbrev templateBounds := VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds

private def registerPorts : List (RegName × RegName) :=
  [("r18_value", "r28_value"),
    ("r18_z", "r28_z"),
    ("r19_value", "r29_value"),
    ("r19_z", "r29_z"),
    ("r19_lane", "r29_lane"),
    ("r20_value", "r30_value"),
    ("r20_z", "r30_z"),
    ("r21_value", "r31_value"),
    ("r21_z", "r31_z"),
    ("r22_value", "r32_value"),
    ("r22_z", "r32_z"),
    ("r23_value", "r33_value"),
    ("r23_z", "r33_z"),
    ("r24_value", "r34_value"),
    ("r24_z", "r34_z")]

private def memoryPorts : List (RegionName × RegionName) :=
  [("candidate_vto_copy_20", "candidate_vto_copy_22"),
    ("candidate_vpow_3", "candidate_vpow_4"),
    ("candidate_vmean", "candidate_vmean_1"),
    ("candidate_vadd_3", "candidate_vadd_4"),
    ("candidate_vrsqrt", "candidate_vrsqrt_1"),
    ("candidate_vmul_13", "candidate_vmul_15"),
    ("candidate_vmul_14", "candidate_vmul_16"),
    ("candidate_vto_copy_1", "candidate_vto_copy_4"),
    ("candidate_vto_copy_21", "candidate_vto_copy_23")]

private def names : Renaming :=
  ⟨registerPorts.foldl (fun p q => p.trans (Equiv.swap q.1 q.2)) (Equiv.refl _),
    memoryPorts.foldl (fun p q => p.trans (Equiv.swap q.1 q.2)) (Equiv.refl _)⟩

private theorem capacity (r : RegionName) (h : r ∈ memoryPorts.map Prod.fst) :
    templateBounds r = sourceBounds names bounds r := by
  have checked : (memoryPorts.map Prod.fst).all
      (fun p => decide (templateBounds p = sourceBounds names bounds p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r h)

private theorem transfer_capacity {M : Algebra Word} :
    Transfers M templateBounds (sourceBounds names bounds) CandidateQueryNorm.normalizationTail := by
  prove_bound_transfer capacity

private theorem normalization_source (shifted : Bool) :
    ProgramCorrespondence names CandidateQueryNorm.normalizationTail
      ((SourceLayout.candidateBody shifted).drop 150 |>.take 36) := by
  cases shifted <;> prove_reduction_correspondence

private theorem inverse_words (p : Renaming) {s : State Word}
    {r q : RegionName} {n : Nat} {word : Nat → Cell Word}
    (renamed : p.regions r = q) (data : MemoryAs s q n word) :
    MemoryAs (relabel p.symm s) r n word := by
  intro i bound
  have inverse : p.symm.regions q = r :=
    (congrArg p.regions.symm renamed).symm.trans (p.regions.symm_apply_apply r)
  have address := congrArg (fun k => (relabel p.symm s).mem k i) inverse
  exact address.symm.trans ((relabel_mem p.symm s q i).trans (data i bound))

private theorem normalize (M : Algebra Word) (shifted : Bool) (s : State Word)
    (widened : MemoryAs s "candidate_vto_copy_22" 32768 (fun _ => fp sixteen32))
    (gain : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds ((SourceLayout.candidateBody shifted).drop 150 |>.take 36) s t ∧
      MemoryAs t "candidate_vto_copy_23" 32768 (fun _ => bf one16) := by
  obtain ⟨t, ran, words, _⟩ := CandidateQueryNorm.execute_tail M (relabel names.symm s)
    (inverse_words names (by decide +kernel) widened) (inverse_words names (by decide +kernel) gain)
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace (model M) templateBounds
    (sourceBounds names bounds) _ transfer_capacity _ ran.safe
  obtain ⟨actual, safe⟩ := (normalization_source shifted).transfer (model M) bounds s t ran.ran safety
  refine ⟨relabel names t, ⟨actual, safe⟩, ?_⟩
  intro i fit
  have address := relabel_mem names t "candidate_vto_copy_21" i
  rw [show names.regions "candidate_vto_copy_21" = "candidate_vto_copy_23" by decide +kernel] at address
  exact address.trans (words i fit)

private theorem partition (shifted : Bool) :
    ((SourceLayout.candidateBody shifted).drop 137).take 8 ++
      (((SourceLayout.candidateBody shifted).drop 145).take 5 ++
        ((SourceLayout.candidateBody shifted).drop 150).take 36) =
      ((SourceLayout.candidateBody shifted).drop 137).take 49 := by
  cases shifted <;> rfl

attribute [local irreducible] KeyNormWiden.evaluate in
theorem candidate (M : Algebra Word) (shifted : Bool) (s : State Word)
    (input : MemoryAs s "input0" 131072 (fun i => bf (tokens i)))
    (projection : MemoryAs s "candidate_vto_copy_3" 163840
      (fun i => bf (if i / 512 < 256 ∧ i % 512 = 0 then sixteen16 else plus16)))
    (gainWeight : MemoryAs s "candidate_vto_copy_4" 256 (fun _ => bf one16)) :
    ∃ t, Trace (model M) bounds ((SourceLayout.candidateBody shifted).drop 137 |>.take 49) s t ∧
      MemoryAs t "candidate_vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "candidate_vto_copy_23" 32768 (fun _ => bf one16) := by
  have weights : MemoryAs s "candidate_vto_copy_3" 163840
      (fun i => bf (initialLatent (decide (i / 512 < 256 ∧ i % 512 = 0)))) := by
    intro i fit
    have word := projection i fit
    by_cases selected : i / 512 < 256 ∧ i % 512 = 0
    · simpa only [initialLatent, decide_eq_true selected, if_pos selected, if_true] using word
    · simpa only [initialLatent, decide_eq_false selected, if_neg selected, if_false] using word
  obtain ⟨a, first, same, raw⟩ := CandidateKeyLatent.execute M shifted bounds s
    (fun i fit => input i (by omega)) weights
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let work := KeyNormWiden.evaluate M 32768 a
  let b := work.val
  have widened := KeyNormWiden.readback M 32768 a (by decide) raw
  have middle := pin
    (show Trace (model M) bounds (KeyNormWiden.code 32768).surfaceBody a b from
      ⟨work.property, KeyNormWiden.safe M 32768 a bounds
        (by decide +kernel) (by decide) (by decide +kernel)⟩)
    (KeyNormWiden.source shifted)
  have gain : MemoryAs b "candidate_vto_copy_4" 256 (fun _ => bf one16) := by
    intro i fit
    exact (KeyNormWiden.frame M 32768 a "candidate_vto_copy_4" i (Or.inl (by decide))).trans
      ((same "candidate_vto_copy_4" i (Or.inl (by decide))).trans (gainWeight i fit))
  obtain ⟨t, last, norm⟩ := normalize M shifted b widened gain
  have runTail := middle.concat last
  have readonly : ((((SourceLayout.candidateBody shifted).drop 145).take 5 ++
      ((SourceLayout.candidateBody shifted).drop 150).take 36).all
        (avoids "candidate_vmm_2")) = Bool.true := by
    cases shifted <;> decide +kernel
  refine ⟨t, pin (first.concat runTail) (partition shifted), ?_, norm⟩
  intro i fit
  exact (preserved
    (model M) "candidate_vmm_2" i _ readonly a t runTail.ran).trans (raw i fit)

private abbrev referenceNames := ProjectionCorrespondence.names

private def keyPorts : List RegionName :=
  ["input0", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vmm_2",
   "candidate_vto_copy_22", "candidate_vpow_4", "candidate_vmean_1", "candidate_vadd_4",
   "candidate_vrsqrt_1", "candidate_vmul_15", "candidate_vmul_16", "candidate_vto_copy_23"]

private theorem reference_capacity (region : RegionName) (h : region ∈ keyPorts) :
    bounds region = sourceBounds referenceNames bounds region := by
  have checked : keyPorts.all (fun r => decide (bounds r = sourceBounds referenceNames bounds r)) =
      Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked region h)

private theorem reference_transfer {M : Algebra Word} (shifted : Bool) :
    Transfers M bounds (sourceBounds referenceNames bounds)
      ((SourceLayout.candidateBody shifted).drop 137 |>.take 49) := by
  cases shifted <;> prove_bound_transfer reference_capacity

private theorem reference_source (shifted : Bool) :
    ProgramCorrespondence referenceNames
      ((SourceLayout.candidateBody shifted).drop 137 |>.take 49)
      ((SourceLayout.referenceBody shifted).drop 252 |>.take 49) := by
  cases shifted <;> prove_reduction_correspondence

private theorem carry_words {s : State Word} {r q : RegionName} {n : Nat} {word : Nat → Cell Word}
    (renamed : referenceNames.regions r = q) (data : MemoryAs s r n word) :
    MemoryAs (relabel referenceNames s) q n word := by
  intro i fit
  have addr := relabel_mem referenceNames s r i
  rw [renamed] at addr
  exact addr.trans (data i fit)

theorem reference (M : Algebra Word) (shifted : Bool) (s : State Word)
    (prepared : Prepared "" s) :
    ∃ t, Trace (model M) bounds ((SourceLayout.referenceBody shifted).drop 252 |>.take 49) s t ∧
      MemoryAs t "vmm_2" 40960 (fun i => bf (initialLatent (decide (i % 320 < 256)))) ∧
      MemoryAs t "vto_copy_23" 32768 (fun _ => bf one16) := by
  obtain ⟨t, ran, raw, normalized⟩ := candidate M shifted (relabel referenceNames.symm s)
    (inverse_words referenceNames (by decide +kernel) prepared.input)
    (inverse_words referenceNames (by decide +kernel) prepared.keyProjection)
    (inverse_words referenceNames (by decide +kernel) prepared.keyGain)
  have safety := VeriTile.Triton.FP.AbsorbCandidateBounds.trace (model M) bounds
    (sourceBounds referenceNames bounds) _ (reference_transfer shifted) _ ran.safe
  obtain ⟨actual, safe⟩ := (reference_source shifted).transfer (model M) bounds s t ran.ran safety
  exact ⟨relabel referenceNames t, ⟨actual, safe⟩,
    carry_words (by decide +kernel) raw, carry_words (by decide +kernel) normalized⟩

#axiomsClean capacity
#axiomsClean transfer_capacity
#axiomsClean normalization_source
#axiomsClean inverse_words
#axiomsClean normalize
#axiomsClean partition
#axiomsClean candidate
#axiomsClean reference_capacity
#axiomsClean reference_transfer
#axiomsClean reference_source
#axiomsClean carry_words
#axiomsClean reference

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_fwd.KeyRun
