import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientRowsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 3200000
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

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r88_value", "r99_value"),
   ("r88_z", "r99_z"),
   ("r89_lane", "r100_lane"),
   ("r89_value", "r100_value"),
   ("r89_z", "r100_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vmul_25", "candidate_vsum_1", "candidate_vto_copy_46", "candidate_vto_copy_47"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 466 5) (slice target 517 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 471 6) (slice target 522 6) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 471 6) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 466 5 ++ slice donor 471 6 = slice donor 466 11 := rfl

private theorem target_layout :
    slice target 517 5 ++ slice target 522 6 = slice target 517 11 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 466 11) (slice target 517 11) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 466 11) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 466 11) (relabel names.symm s) t) :
    Trace M limits (slice target 517 11) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r98_value", "r122_value"),
   ("r98_z", "r122_z"),
   ("r99_lane", "r123_lane"),
   ("r99_value", "r123_value"),
   ("r99_z", "r123_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vmul_31", "candidate_vsum_3", "candidate_vto_copy_55", "candidate_vto_copy_56"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 518 5) (slice target 626 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 523 6) (slice target 631 6) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 518 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 523 6) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 518 5 ++ slice donor 523 6 = slice donor 518 11 := rfl

private theorem target_layout :
    slice target 626 5 ++ slice target 631 6 = slice target 626 11 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 518 11) (slice target 626 11) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 518 11) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 518 11) (relabel names.symm s) t) :
    Trace M limits (slice target 626 11) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientRowsSource
