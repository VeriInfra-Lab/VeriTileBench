import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateQueryNorm
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryNormalizationSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody Bool.false
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev limits := ProjectionPrefix.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "candidate_vto_copy", "candidate_vmm", "candidate_vto_copy_20", "candidate_vpow_3", "candidate_vmean", "candidate_vadd_3", "candidate_vrsqrt", "candidate_vmul_13", "candidate_vto_copy_1", "candidate_vmul_14", "candidate_vto_copy_21"]

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons head _ tail => exact .cons head tail


namespace Reference

private def registers : List (RegName × RegName) :=
  [("r16_row", "r38_row"),
   ("r16_col", "r38_col"),
   ("r16_lane", "r38_lane"),
   ("r16_left", "r38_left"),
   ("r16_right", "r38_right"),
   ("r16_value", "r38_value"),
   ("r17_z", "r39_z"),
   ("r17_value", "r39_value"),
   ("r18_z", "r40_z"),
   ("r18_value", "r40_value"),
   ("r19_z", "r41_z"),
   ("r19_lane", "r41_lane"),
   ("r19_value", "r41_value"),
   ("r20_z", "r42_z"),
   ("r20_value", "r42_value"),
   ("r21_z", "r43_z"),
   ("r21_value", "r43_value"),
   ("r22_z", "r44_z"),
   ("r22_value", "r44_value"),
   ("r23_z", "r45_z"),
   ("r23_value", "r45_value"),
   ("r24_z", "r46_z"),
   ("r24_value", "r46_value")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vto_copy", "vto_copy"),
   ("candidate_vmm", "vmm"),
   ("candidate_vto_copy_20", "vto_copy_18"),
   ("candidate_vpow_3", "vpow_2"),
   ("candidate_vmean", "vmean"),
   ("candidate_vadd_3", "vadd_2"),
   ("candidate_vrsqrt", "vrsqrt"),
   ("candidate_vmul_13", "vmul_9"),
   ("candidate_vto_copy_1", "vto_copy_1"),
   ("candidate_vmul_14", "vmul_10"),
   ("candidate_vto_copy_21", "vto_copy_19")]

private def swaps {α : Type} (pairs : List (α × α)) : List (α × α) :=
  pairs ++ pairs.map Prod.swap

def names : Renaming :=
  ⟨equivalence (swaps registers) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence (swaps regions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev body := Kernels.original.surfaceBody

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun port => decide (former port = sourceBounds names limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem same0 :
    ProgramCorrespondence names (slice donor 80 8) (slice body 182 8) := by
  prove_gradient_correspondence

private theorem safe0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 80 8) := by
  prove_bound_transfer capacity

private theorem same1 :
    ProgramCorrespondence names (slice donor 88 16) (slice body 190 16) := by
  prove_gradient_correspondence

private theorem safe1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 88 16) := by
  prove_bound_transfer capacity

private theorem same2 :
    ProgramCorrespondence names (slice donor 104 14) (slice body 206 14) := by
  prove_gradient_correspondence

private theorem safe2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 104 14) := by
  prove_bound_transfer capacity

private theorem same3 :
    ProgramCorrespondence names (slice donor 118 11) (slice body 220 11) := by
  prove_gradient_correspondence

private theorem safe3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 118 11) := by
  prove_bound_transfer capacity

private theorem donorParts :
    slice donor 80 8 ++ (slice donor 88 16 ++ (slice donor 104 14 ++ slice donor 118 11)) =
      slice donor 80 49 := rfl

private theorem bodyParts :
    slice body 182 8 ++ (slice body 190 16 ++ (slice body 206 14 ++ slice body 220 11)) =
      slice body 182 49 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 80 49) (relabel names.symm s) t) :
    Trace M limits (slice body 182 49) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 80 49) (slice body 182 49) :=
    donorParts ▸ bodyParts ▸ join same0 (join same1 (join same2 same3))
  have safety : Transfers M former (sourceBounds names limits) (slice donor 80 49) :=
    donorParts ▸ append (safe0 M) (append (safe1 M) (append (safe2 M) (safe3 M)))
  exact source.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ safety _ ran.safe)

#axiomsClean transport

end Reference


namespace Candidate

private def registers : List (RegName × RegName) :=
  [("r16_row", "r29_row"),
   ("r16_col", "r29_col"),
   ("r16_lane", "r29_lane"),
   ("r16_left", "r29_left"),
   ("r16_right", "r29_right"),
   ("r16_value", "r29_value"),
   ("r17_z", "r30_z"),
   ("r17_value", "r30_value"),
   ("r18_z", "r31_z"),
   ("r18_value", "r31_value"),
   ("r19_z", "r32_z"),
   ("r19_lane", "r32_lane"),
   ("r19_value", "r32_value"),
   ("r20_z", "r33_z"),
   ("r20_value", "r33_value"),
   ("r21_z", "r34_z"),
   ("r21_value", "r34_value"),
   ("r22_z", "r35_z"),
   ("r22_value", "r35_value"),
   ("r23_z", "r36_z"),
   ("r23_value", "r36_value"),
   ("r24_z", "r37_z"),
   ("r24_value", "r37_value")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vto_copy_20", "candidate_vto_copy_18"),
   ("candidate_vpow_3", "candidate_vpow_2"),
   ("candidate_vadd_3", "candidate_vadd_2"),
   ("candidate_vmul_13", "candidate_vmul_9"),
   ("candidate_vmul_14", "candidate_vmul_10"),
   ("candidate_vto_copy_21", "candidate_vto_copy_19")]

private def swaps {α : Type} (pairs : List (α × α)) : List (α × α) :=
  pairs ++ pairs.map Prod.swap

def names : Renaming :=
  ⟨equivalence (swaps registers) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence (swaps regions) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private abbrev body := Kernels.candidate.surfaceBody

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun port => decide (former port = sourceBounds names limits port)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem same0 :
    ProgramCorrespondence names (slice donor 80 8) (slice body 144 8) := by
  prove_gradient_correspondence

private theorem safe0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 80 8) := by
  prove_bound_transfer capacity

private theorem same1 :
    ProgramCorrespondence names (slice donor 88 16) (slice body 152 16) := by
  prove_gradient_correspondence

private theorem safe1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 88 16) := by
  prove_bound_transfer capacity

private theorem same2 :
    ProgramCorrespondence names (slice donor 104 14) (slice body 168 14) := by
  prove_gradient_correspondence

private theorem safe2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 104 14) := by
  prove_bound_transfer capacity

private theorem same3 :
    ProgramCorrespondence names (slice donor 118 11) (slice body 182 11) := by
  prove_gradient_correspondence

private theorem safe3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 118 11) := by
  prove_bound_transfer capacity

private theorem donorParts :
    slice donor 80 8 ++ (slice donor 88 16 ++ (slice donor 104 14 ++ slice donor 118 11)) =
      slice donor 80 49 := rfl

private theorem bodyParts :
    slice body 144 8 ++ (slice body 152 16 ++ (slice body 168 14 ++ slice body 182 11)) =
      slice body 144 49 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 80 49) (relabel names.symm s) t) :
    Trace M limits (slice body 144 49) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 80 49) (slice body 144 49) :=
    donorParts ▸ bodyParts ▸ join same0 (join same1 (join same2 same3))
  have safety : Transfers M former (sourceBounds names limits) (slice donor 80 49) :=
    donorParts ▸ append (safe0 M) (append (safe1 M) (append (safe2 M) (safe3 M)))
  exact source.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ safety _ ran.safe)

#axiomsClean transport

end Candidate


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.QueryNormalizationSource

