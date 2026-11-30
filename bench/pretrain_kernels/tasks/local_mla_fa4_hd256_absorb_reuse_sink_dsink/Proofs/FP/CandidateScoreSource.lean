import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_fwd.Proofs.FP.ProjectionPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateScoreSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev target := Kernels.candidate.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

namespace First

private abbrev former := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r50_value", "r52_value"),
   ("r50_z", "r52_z"),
   ("r51_value", "r53_value"),
   ("r51_z", "r53_z"),
   ("r52_col", "r54_col"),
   ("r52_group", "r54_group"),
   ("r52_lane", "r54_lane"),
   ("r52_left", "r54_left"),
   ("r52_right", "r54_right"),
   ("r52_row", "r54_row"),
   ("r50_value", "r54_value"),
   ("r51_value", "r55_value"),
   ("r51_z", "r55_z"),
   ("r50_value", "r56_value"),
   ("r54_z", "r56_z"),
   ("r55_col", "r57_col"),
   ("r55_lane", "r57_lane"),
   ("r55_left", "r57_left"),
   ("r55_right", "r57_right"),
   ("r55_row", "r57_row"),
   ("r51_value", "r57_value"),
   ("r50_value", "r58_value"),
   ("r54_z", "r58_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vto_copy_19", "candidate_vto_copy_22"),
   ("candidate_vto_copy_20", "candidate_vto_copy_23"),
   ("candidate_vto_copy_21", "candidate_vto_copy_24"),
   ("candidate_vto_copy_19", "candidate_vto_copy_25"),
   ("candidate_vto_copy_20", "candidate_vto_copy_26")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vbmm", "candidate_vbmm_1", "candidate_vcat",
   "candidate_vcat_1", "candidate_vmm_3", "candidate_vto_copy_19", "candidate_vto_copy_20",
   "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 260 19) (slice target 270 19) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 279 18) (slice target 289 18) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 260 19) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 279 18) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 260 19 ++ slice donor 279 18 = slice donor 260 37 := rfl

private theorem target_layout :
    slice target 270 19 ++ slice target 289 18 = slice target 270 37 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 260 37) (slice target 270 37) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 260 37) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 260 37) (relabel names.symm s) t) :
    Trace M limits (slice target 270 37) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_absorb_fwd.ProjectionPrelude.bounds
private abbrev donor := local_mla_fa4_absorb_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r65_value", "r70_value"),
   ("r65_z", "r70_z"),
   ("r66_value", "r71_value"),
   ("r66_z", "r71_z"),
   ("r67_col", "r72_col"),
   ("r67_group", "r72_group"),
   ("r67_lane", "r72_lane"),
   ("r67_left", "r72_left"),
   ("r67_right", "r72_right"),
   ("r67_row", "r72_row"),
   ("r67_value", "r72_value"),
   ("r68_value", "r73_value"),
   ("r68_z", "r73_z"),
   ("r69_value", "r74_value"),
   ("r69_z", "r74_z"),
   ("r70_col", "r75_col"),
   ("r70_lane", "r75_lane"),
   ("r70_left", "r75_left"),
   ("r70_right", "r75_right"),
   ("r70_row", "r75_row"),
   ("r65_value", "r75_value"),
   ("r66_value", "r76_value"),
   ("r66_z", "r76_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vto_copy_19", "candidate_vto_copy_22"),
   ("candidate_vto_copy_25", "candidate_vto_copy_29"),
   ("candidate_vto_copy_26", "candidate_vto_copy_30"),
   ("candidate_vto_copy_27", "candidate_vto_copy_31"),
   ("candidate_vto_copy_28", "candidate_vto_copy_32")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_8", "candidate_vbmm", "candidate_vbmm_2", "candidate_vcat",
   "candidate_vcat_1", "candidate_vmm_5", "candidate_vto_copy_19", "candidate_vto_copy_25",
   "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 343 19) (slice target 374 19) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 362 18) (slice target 393 18) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 343 19) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 362 18) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 343 19 ++ slice donor 362 18 = slice donor 343 37 := rfl

private theorem target_layout :
    slice target 374 19 ++ slice target 393 18 = slice target 374 37 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 343 37) (slice target 374 37) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 343 37) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 343 37) (relabel names.symm s) t) :
    Trace M limits (slice target 374 37) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateScoreSource
