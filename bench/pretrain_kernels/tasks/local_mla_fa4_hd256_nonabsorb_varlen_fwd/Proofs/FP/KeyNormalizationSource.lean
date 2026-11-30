import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.KeyRun
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.KeyNormalizationSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.candidateBody Bool.false
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := ProjectionPrefix.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["input0", "candidate_vto_copy_3", "candidate_vmm_2", "candidate_vto_copy_22", "candidate_vpow_4", "candidate_vmean_1", "candidate_vadd_4", "candidate_vrsqrt_1", "candidate_vmul_15", "candidate_vto_copy_4", "candidate_vmul_16", "candidate_vto_copy_23"]

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons head _ tail => exact .cons head tail


namespace Reference

private def registers : List (RegName × RegName) :=
  [("r26_row", "r48_row"),
   ("r26_col", "r48_col"),
   ("r26_lane", "r48_lane"),
   ("r26_left", "r48_left"),
   ("r26_right", "r48_right"),
   ("r26_value", "r48_value"),
   ("r27_z", "r49_z"),
   ("r27_value", "r49_value"),
   ("r28_z", "r50_z"),
   ("r28_value", "r50_value"),
   ("r29_z", "r51_z"),
   ("r29_lane", "r51_lane"),
   ("r29_value", "r51_value"),
   ("r30_z", "r52_z"),
   ("r30_value", "r52_value"),
   ("r31_z", "r53_z"),
   ("r31_value", "r53_value"),
   ("r32_z", "r54_z"),
   ("r32_value", "r54_value"),
   ("r33_z", "r55_z"),
   ("r33_value", "r55_value"),
   ("r34_z", "r56_z"),
   ("r34_value", "r56_value")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vto_copy_3", "vto_copy_3"),
   ("candidate_vmm_2", "vmm_2"),
   ("candidate_vto_copy_22", "vto_copy_20"),
   ("candidate_vpow_4", "vpow_3"),
   ("candidate_vmean_1", "vmean_1"),
   ("candidate_vadd_4", "vadd_3"),
   ("candidate_vrsqrt_1", "vrsqrt_1"),
   ("candidate_vmul_15", "vmul_11"),
   ("candidate_vto_copy_4", "vto_copy_4"),
   ("candidate_vmul_16", "vmul_12"),
   ("candidate_vto_copy_23", "vto_copy_21")]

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
    ProgramCorrespondence names (slice donor 137 8) (slice body 239 8) := by
  prove_gradient_correspondence

private theorem safe0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 137 8) := by
  prove_bound_transfer capacity

private theorem same1 :
    ProgramCorrespondence names (slice donor 145 16) (slice body 247 16) := by
  prove_gradient_correspondence

private theorem safe1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 145 16) := by
  prove_bound_transfer capacity

private theorem same2 :
    ProgramCorrespondence names (slice donor 161 14) (slice body 263 14) := by
  prove_gradient_correspondence

private theorem safe2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 161 14) := by
  prove_bound_transfer capacity

private theorem same3 :
    ProgramCorrespondence names (slice donor 175 11) (slice body 277 11) := by
  prove_gradient_correspondence

private theorem safe3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 175 11) := by
  prove_bound_transfer capacity

private theorem donorParts :
    slice donor 137 8 ++ (slice donor 145 16 ++ (slice donor 161 14 ++ slice donor 175 11)) =
      slice donor 137 49 := rfl

private theorem bodyParts :
    slice body 239 8 ++ (slice body 247 16 ++ (slice body 263 14 ++ slice body 277 11)) =
      slice body 239 49 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 137 49) (relabel names.symm s) t) :
    Trace M limits (slice body 239 49) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 137 49) (slice body 239 49) :=
    donorParts ▸ bodyParts ▸ join same0 (join same1 (join same2 same3))
  have safety : Transfers M former (sourceBounds names limits) (slice donor 137 49) :=
    donorParts ▸ append (safe0 M) (append (safe1 M) (append (safe2 M) (safe3 M)))
  exact source.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ safety _ ran.safe)

#axiomsClean transport

end Reference


namespace Candidate

private def registers : List (RegName × RegName) :=
  [("r26_row", "r39_row"),
   ("r26_col", "r39_col"),
   ("r26_lane", "r39_lane"),
   ("r26_left", "r39_left"),
   ("r26_right", "r39_right"),
   ("r26_value", "r39_value"),
   ("r27_z", "r40_z"),
   ("r27_value", "r40_value"),
   ("r28_z", "r41_z"),
   ("r28_value", "r41_value"),
   ("r29_z", "r42_z"),
   ("r29_lane", "r42_lane"),
   ("r29_value", "r42_value"),
   ("r30_z", "r43_z"),
   ("r30_value", "r43_value"),
   ("r31_z", "r44_z"),
   ("r31_value", "r44_value"),
   ("r32_z", "r45_z"),
   ("r32_value", "r45_value"),
   ("r33_z", "r46_z"),
   ("r33_value", "r46_value"),
   ("r34_z", "r47_z"),
   ("r34_value", "r47_value")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vto_copy_22", "candidate_vto_copy_20"),
   ("candidate_vpow_4", "candidate_vpow_3"),
   ("candidate_vadd_4", "candidate_vadd_3"),
   ("candidate_vmul_15", "candidate_vmul_11"),
   ("candidate_vmul_16", "candidate_vmul_12"),
   ("candidate_vto_copy_23", "candidate_vto_copy_21")]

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
    ProgramCorrespondence names (slice donor 137 8) (slice body 201 8) := by
  prove_gradient_correspondence

private theorem safe0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 137 8) := by
  prove_bound_transfer capacity

private theorem same1 :
    ProgramCorrespondence names (slice donor 145 16) (slice body 209 16) := by
  prove_gradient_correspondence

private theorem safe1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 145 16) := by
  prove_bound_transfer capacity

private theorem same2 :
    ProgramCorrespondence names (slice donor 161 14) (slice body 225 14) := by
  prove_gradient_correspondence

private theorem safe2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 161 14) := by
  prove_bound_transfer capacity

private theorem same3 :
    ProgramCorrespondence names (slice donor 175 11) (slice body 239 11) := by
  prove_gradient_correspondence

private theorem safe3 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 175 11) := by
  prove_bound_transfer capacity

private theorem donorParts :
    slice donor 137 8 ++ (slice donor 145 16 ++ (slice donor 161 14 ++ slice donor 175 11)) =
      slice donor 137 49 := rfl

private theorem bodyParts :
    slice body 201 8 ++ (slice body 209 16 ++ (slice body 225 14 ++ slice body 239 11)) =
      slice body 201 49 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (slice donor 137 49) (relabel names.symm s) t) :
    Trace M limits (slice body 201 49) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 137 49) (slice body 201 49) :=
    donorParts ▸ bodyParts ▸ join same0 (join same1 (join same2 same3))
  have safety : Transfers M former (sourceBounds names limits) (slice donor 137 49) :=
    donorParts ▸ append (safe0 M) (append (safe1 M) (append (safe2 M) (safe3 M)))
  exact source.transfer_trace M limits s t ran.ran
    (trace M former (sourceBounds names limits) _ safety _ ran.safe)

#axiomsClean transport

end Candidate


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.KeyNormalizationSource

