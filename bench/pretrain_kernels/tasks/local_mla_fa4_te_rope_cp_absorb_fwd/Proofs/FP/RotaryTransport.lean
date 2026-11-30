import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.CandidatePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.FrequencyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RotaryTransport

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf headLane initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open ReferenceSource (slice former limits)
open ProjectionSource (body machine)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
attribute [local irreducible] Transfers
set_option linter.unnecessarySimpa false

private abbrev before := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody Bool.true
private abbrev target := Kernels.candidate.surfaceBody


private theorem read_backwards (names : Renaming) {r q : RegionName} {s : State Word} {n : Nat}
    {words : Nat → Cell Word} (same : names.regions r = q) (input : MemoryAs s q n words) :
    MemoryAs (relabel names.symm s) r n words := by
  have transfer : names.symm.regions q = r := by
    change names.regions.symm q = r
    rw [← same, Equiv.symm_apply_apply]
  intro i hi
  have cell := relabel_mem names.symm s q i
  rw [transfer] at cell
  exact cell.trans (input i hi)

private theorem zero_forwards (names : Renaming) {r q : RegionName} {s : State Word} {n : Nat}
    (same : names.regions r = q) (input : ZeroMemory s r n) :
    ZeroMemory (relabel names s) q n := by
  intro i hi
  obtain ⟨sign, word⟩ := input i hi
  have cell := relabel_mem names s r i
  rw [same] at cell
  exact ⟨sign, cell.trans word⟩

namespace Frequency

def names : Renaming :=
  ⟨(List.formPerm (["r35_value", "r42_value"] : List RegName)) |>.trans (List.formPerm (["r35_z", "r42_z"] : List RegName)) |>.trans (List.formPerm (["r36_value", "r43_value"] : List RegName)) |>.trans (List.formPerm (["r36_z", "r43_z"] : List RegName)) |>.trans (List.formPerm (["r37_value", "r44_value"] : List RegName)) |>.trans (List.formPerm (["r37_z", "r44_z"] : List RegName)) |>.trans (List.formPerm (["r38_value", "r45_value"] : List RegName)) |>.trans (List.formPerm (["r38_z", "r45_z"] : List RegName)),
    Equiv.refl _⟩

private def ports : List RegionName := ["candidate_vdiv_2", "candidate_vmul_17", "candidate_vpow_5", "candidate_vreciprocal_2"]

private theorem capacity (reuse : Bool) (region : RegionName) (member : region ∈ ports) :
    former region = sourceBounds names (limits reuse) region := by
  have all : ports.all (fun r => decide (former r = sourceBounds names (limits reuse) r)) = Bool.true := by
    cases reuse <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all region member)

private theorem correspondence (reuse : Bool) :
    ProgramCorrespondence names (slice before 186 20) (slice (body reuse) 228 20) := by
  have common : ProgramCorrespondence names (slice before 186 20) (slice target 228 20) := by
    first | prove_reduction_correspondence | prove_position_correspondence
  cases reuse <;> exact common

private theorem bounds (M : Algebra Word) (reuse : Bool) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 186 20) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem move (rest : Algebra Word) (reuse : Bool) (s t : State Word)
    (ran : Trace (machine rest) former (slice before 186 20) (relabel names.symm s) t) :
    Trace (machine rest) (limits reuse) (slice (body reuse) 228 20) s (relabel names t) :=
  (correspondence reuse).transfer_trace _ _ s t ran.ran
    (trace _ _ _ _ (bounds _ reuse) _ ran.safe)

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 228 20) s t ∧
      OriginLanes t "candidate_vmul_17" local_mla_fa4_te_rope_thd_absorb_fwd.CandidatePosition.frequency := by
  obtain ⟨t, ran, words⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.FrequencyRun.Candidate.execute
    (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos (withKeyWidth rest)) Bool.true (relabel names.symm s)
  refine ⟨relabel names t, move rest reuse s t ran, ?_⟩
  intro lane
  have cell := relabel_mem names t "candidate_vmul_17" lane.val
  change (relabel names t).mem "candidate_vmul_17" lane.val = _ at cell
  exact cell.trans (words lane)

#axiomsClean execute

end Frequency

namespace QueryRotation

def names : Renaming :=
  ⟨(List.formPerm (["r45_value", "r53_value"] : List RegName)) |>.trans (List.formPerm (["r45_z", "r53_z"] : List RegName)) |>.trans (List.formPerm (["r46_value", "r54_value"] : List RegName)) |>.trans (List.formPerm (["r46_z", "r54_z"] : List RegName)) |>.trans (List.formPerm (["r47_value", "r55_value"] : List RegName)) |>.trans (List.formPerm (["r47_z", "r55_z"] : List RegName)) |>.trans (List.formPerm (["r48_value", "r56_value"] : List RegName)) |>.trans (List.formPerm (["r48_z", "r56_z"] : List RegName)) |>.trans (List.formPerm (["r49_value", "r57_value"] : List RegName)) |>.trans (List.formPerm (["r49_z", "r57_z"] : List RegName)),
    (List.formPerm (["candidate_vadd_5", "candidate_vadd_6"] : List RegionName)) |>.trans (List.formPerm (["candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26"] : List RegionName))⟩

private def ports : List RegionName := ["candidate_vadd_5", "candidate_vmm_1", "candidate_vmul_19", "candidate_vmul_20", "candidate_vneg", "candidate_vstack", "candidate_vto_copy_24", "candidate_vto_copy_25"]

private theorem capacity (reuse : Bool) (region : RegionName) (member : region ∈ ports) :
    former region = sourceBounds names (limits reuse) region := by
  have all : ports.all (fun r => decide (former r = sourceBounds names (limits reuse) r)) = Bool.true := by
    cases reuse <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all region member)

private theorem correspondence (reuse : Bool) :
    ProgramCorrespondence names (slice before 236 25) (slice (body reuse) 283 25) := by
  have common : ProgramCorrespondence names (slice before 236 25) (slice target 283 25) := by
    first | prove_reduction_correspondence | prove_position_correspondence
  cases reuse <;> exact common

private theorem bounds (M : Algebra Word) (reuse : Bool) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 236 25) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem move (rest : Algebra Word) (reuse : Bool) (s t : State Word)
    (ran : Trace (machine rest) former (slice before 236 25) (relabel names.symm s) t) :
    Trace (machine rest) (limits reuse) (slice (body reuse) 283 25) s (relabel names t) :=
  (correspondence reuse).transfer_trace _ _ s t ran.ran
    (trace _ _ _ _ (bounds _ reuse) _ ran.safe)

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (projected : MemoryAs s "candidate_vmm_1" 1536
      (fun i => bf (headLane Bool.true (decide (i % 192 = 0)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_25" 64 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_26" 64 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 64, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 64, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 283 25) s t ∧
      ZeroMemory t "candidate_vadd_6" 512 := by
  obtain ⟨t, ran, zeros⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationRun.Query.execute
    (withKeyWidth rest) Bool.true (relabel names.symm s)
    (read_backwards names (by decide +kernel) projected)
    cosine sine (read_backwards names (by decide +kernel) cosWords)
    (read_backwards names (by decide +kernel) sinWords) cosFinite sinFinite
  exact ⟨relabel names t, move rest reuse s t ran, zero_forwards names (by decide +kernel) zeros⟩

#axiomsClean execute

end QueryRotation

namespace KeyRotation

def names : Renaming :=
  ⟨(List.formPerm (["r55_value", "r62_value"] : List RegName)) |>.trans (List.formPerm (["r55_z", "r62_z"] : List RegName)) |>.trans (List.formPerm (["r56_value", "r63_value"] : List RegName)) |>.trans (List.formPerm (["r56_z", "r63_z"] : List RegName)) |>.trans (List.formPerm (["r57_value", "r64_value"] : List RegName)) |>.trans (List.formPerm (["r57_z", "r64_z"] : List RegName)) |>.trans (List.formPerm (["r58_value", "r65_value"] : List RegName)) |>.trans (List.formPerm (["r58_z", "r65_z"] : List RegName)) |>.trans (List.formPerm (["r59_value", "r66_value"] : List RegName)) |>.trans (List.formPerm (["r59_z", "r66_z"] : List RegName)),
    (List.formPerm (["candidate_vadd_6", "candidate_vadd_7"] : List RegionName)) |>.trans (List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"] : List RegionName))⟩

private def ports : List RegionName := ["candidate_vadd_6", "candidate_vmm_2", "candidate_vmul_21", "candidate_vmul_22", "candidate_vneg_1", "candidate_vstack_1", "candidate_vto_copy_26", "candidate_vto_copy_27"]

private theorem capacity (reuse : Bool) (region : RegionName) (member : region ∈ ports) :
    former region = sourceBounds names (limits reuse) region := by
  have all : ports.all (fun r => decide (former r = sourceBounds names (limits reuse) r)) = Bool.true := by
    cases reuse <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all region member)

private theorem correspondence (reuse : Bool) :
    ProgramCorrespondence names (slice before 286 25) (slice (body reuse) 328 25) := by
  have common : ProgramCorrespondence names (slice before 286 25) (slice target 328 25) := by
    first | prove_reduction_correspondence | prove_position_correspondence
  cases reuse <;> exact common

private theorem bounds (M : Algebra Word) (reuse : Bool) :
    Transfers M former (sourceBounds names (limits reuse)) (slice before 286 25) := by
  have capacityAt := capacity reuse
  prove_bound_transfer capacityAt

private theorem move (rest : Algebra Word) (reuse : Bool) (s t : State Word)
    (ran : Trace (machine rest) former (slice before 286 25) (relabel names.symm s) t) :
    Trace (machine rest) (limits reuse) (slice (body reuse) 328 25) s (relabel names t) :=
  (correspondence reuse).transfer_trace _ _ s t ran.ran
    (trace _ _ _ _ (bounds _ reuse) _ ran.safe)

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (projected : MemoryAs s "candidate_vmm_2" 576
      (fun i => bf (initialLatent (decide (i % 576 < 512)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_27" 64 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_28" 64 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 64, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 64, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 328 25) s t ∧
      ZeroMemory t "candidate_vadd_7" 64 := by
  obtain ⟨t, ran, zeros⟩ := local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationRun.Key.execute
    (withKeyWidth rest) Bool.true (relabel names.symm s)
    (read_backwards names (by decide +kernel) projected)
    cosine sine (read_backwards names (by decide +kernel) cosWords)
    (read_backwards names (by decide +kernel) sinWords) cosFinite sinFinite
  exact ⟨relabel names t, move rest reuse s t ran, zero_forwards names (by decide +kernel) zeros⟩

#axiomsClean execute

end KeyRotation

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.RotaryTransport
