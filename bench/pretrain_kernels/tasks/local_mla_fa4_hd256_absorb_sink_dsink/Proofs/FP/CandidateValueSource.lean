import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueSource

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

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r66_value", "r67_value"),
   ("r66_z", "r67_z"),
   ("r67_col", "r68_col"),
   ("r67_group", "r68_group"),
   ("r67_lane", "r68_lane"),
   ("r67_left", "r68_left"),
   ("r67_right", "r68_right"),
   ("r67_row", "r68_row"),
   ("r66_value", "r68_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm_1", "candidate_vbmm_5"),
   ("candidate_vbmm_3", "candidate_vbmm_7"),
   ("candidate_vsoftmax", "candidate_vsoftmax_2"),
   ("candidate_vto_copy_25", "candidate_vto_copy_38")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_3", "candidate_vsoftmax", "candidate_vto_copy_25"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 341 5) (slice target 349 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 346 4) (slice target 354 4) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 341 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 346 4) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 341 5 ++ slice donor 346 4 = slice donor 341 9 := rfl

private theorem target_layout :
    slice target 349 5 ++ slice target 354 4 = slice target 349 9 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 341 9) (slice target 349 9) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 341 9) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 341 9) (relabel names.symm s) t) :
    Trace M limits (slice target 349 9) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r79_value", "r81_value"),
   ("r79_z", "r81_z"),
   ("r80_col", "r82_col"),
   ("r80_group", "r82_group"),
   ("r80_lane", "r82_lane"),
   ("r80_left", "r82_left"),
   ("r80_right", "r82_right"),
   ("r80_row", "r82_row"),
   ("r80_value", "r82_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm_1", "candidate_vbmm_5"),
   ("candidate_vbmm_1", "candidate_vbmm_9"),
   ("candidate_vsoftmax_1", "candidate_vsoftmax_3"),
   ("candidate_vto_copy_29", "candidate_vto_copy_42")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_5", "candidate_vsoftmax_1", "candidate_vto_copy_29"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 407 5) (slice target 426 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 412 4) (slice target 431 4) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 407 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 412 4) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 407 5 ++ slice donor 412 4 = slice donor 407 9 := rfl

private theorem target_layout :
    slice target 426 5 ++ slice target 431 4 = slice target 426 9 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 407 9) (slice target 426 9) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 407 9) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 407 9) (relabel names.symm s) t) :
    Trace M limits (slice target 426 9) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateValueSource
