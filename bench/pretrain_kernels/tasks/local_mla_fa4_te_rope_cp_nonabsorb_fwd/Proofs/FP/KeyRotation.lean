import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.CandidateKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RotaryTransport

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.KeyRotation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf initialLatent)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ProjectionSource (body machine)
open ReferenceSource (limits former)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17500000
attribute [local irreducible] Transfers relabel

private abbrev before := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.candidateBody Bool.true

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

def names : Renaming :=
  ⟨(List.formPerm (["r55_value", "r62_value"] : List RegName)) |>.trans (List.formPerm (["r55_z", "r62_z"] : List RegName)) |>.trans (List.formPerm (["r56_value", "r63_value"] : List RegName)) |>.trans (List.formPerm (["r56_z", "r63_z"] : List RegName)) |>.trans (List.formPerm (["r57_value", "r64_value"] : List RegName)) |>.trans (List.formPerm (["r57_z", "r64_z"] : List RegName)) |>.trans (List.formPerm (["r58_value", "r65_value"] : List RegName)) |>.trans (List.formPerm (["r58_z", "r65_z"] : List RegName)) |>.trans (List.formPerm (["r59_value", "r66_value"] : List RegName)) |>.trans (List.formPerm (["r59_z", "r66_z"] : List RegName)),
    (List.formPerm (["candidate_vadd_6", "candidate_vadd_7"] : List RegionName)) |>.trans (List.formPerm (["candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"] : List RegionName))⟩

private def ports : List RegionName := ["candidate_vadd_6", "candidate_vmm_2", "candidate_vmul_21", "candidate_vmul_22", "candidate_vneg_1", "candidate_vstack_1", "candidate_vto_copy_26", "candidate_vto_copy_27"]

private theorem capacity (region : RegionName) (member : region ∈ ports) :
    former region = sourceBounds names limits region := by
  have all : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all region member)

private theorem correspondence :
    ProgramCorrespondence names (slice before 286 25) (slice body 328 25) := by
  first | prove_reduction_correspondence | prove_position_correspondence

private theorem bounds (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice before 286 25) := by
  have capacityAt := capacity
  prove_bound_transfer capacityAt

private theorem move (rest : Algebra Word) (s t : State Word)
    (ran : Trace (machine rest) former (slice before 286 25) (relabel names.symm s) t) :
    Trace (machine rest) limits (slice body 328 25) s (relabel names t) :=
  (correspondence).transfer_trace _ _ s t ran.ran
    (trace _ _ _ _ (bounds _) _ ran.safe)

theorem execute (rest : Algebra Word) (s : State Word)
    (projected : MemoryAs s "candidate_vmm_2" 320
      (fun i => bf (initialLatent (decide (i % 320 < 256)))))
    (cosine sine : Nat → FP.Value .bf16)
    (cosWords : MemoryAs s "candidate_vto_copy_27" 64 (fun i => bf (cosine i)))
    (sinWords : MemoryAs s "candidate_vto_copy_28" 64 (fun i => bf (sine i)))
    (cosFinite : ∀ i < 64, ∃ sign magnitude, (cosine i).decode = .finite sign magnitude)
    (sinFinite : ∀ i < 64, ∃ sign magnitude, (sine i).decode = .finite sign magnitude) :
    ∃ t, Trace (machine rest) limits (slice body 328 25) s t ∧
      ZeroMemory t "candidate_vadd_7" 64 := by
  obtain ⟨t, ran, zeros⟩ := local_mla_fa4_te_rope_thd_nonabsorb_fwd.CandidateKeyRotation.execute
    (withKeyWidth rest) Bool.true (relabel names.symm s)
    (read_backwards names (by decide +kernel) projected)
    cosine sine (read_backwards names (by decide +kernel) cosWords)
    (read_backwards names (by decide +kernel) sinWords) cosFinite sinFinite
  exact ⟨relabel names t, move rest s t ran, zero_forwards names (by decide +kernel) zeros⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.KeyRotation
