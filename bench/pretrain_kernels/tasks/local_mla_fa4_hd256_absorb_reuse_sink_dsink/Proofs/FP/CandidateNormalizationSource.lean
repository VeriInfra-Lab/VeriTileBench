import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateNormalizationSource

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

namespace NormalizeFirst

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  []

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_7", "candidate_vcat_2"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_2"),
   ("candidate_vsoftmax_2", "candidate_vsoftmax"),
   ("candidate_vto_copy_37", "candidate_vto_copy_27")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_7", "candidate_vmasked_fill_4", "candidate_vsoftmax_2", "candidate_vto_copy_18",
   "candidate_vto_copy_37"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 328 10) (slice target 329 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 338 11) (slice target 339 11) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 328 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 338 11) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 328 10 ++ slice donor 338 11 = slice donor 328 21 := rfl

private theorem target_layout :
    slice target 329 10 ++ slice target 339 11 = slice target 329 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 328 21) (slice target 329 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 328 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 328 21) (relabel names.symm s) t) :
    Trace M limits (slice target 329 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end NormalizeFirst

namespace NormalizeSecond

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r78_value", "r82_value"),
   ("r78_z", "r82_z"),
   ("r79_value", "r83_value"),
   ("r79_z", "r83_z"),
   ("r80_lane", "r84_lane"),
   ("r80_maximum", "r84_maximum"),
   ("r80_row_values", "r84_row_values"),
   ("r80_total", "r84_total"),
   ("r80_value", "r84_value"),
   ("r80_weights", "r84_weights"),
   ("r80_z", "r84_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_8", "candidate_vcat_3"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_3"),
   ("candidate_vsoftmax_3", "candidate_vsoftmax_1"),
   ("candidate_vto_copy_41", "candidate_vto_copy_33")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_8", "candidate_vmasked_fill_5", "candidate_vsoftmax_3", "candidate_vto_copy_18",
   "candidate_vto_copy_41"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 405 10) (slice target 433 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 415 11) (slice target 443 11) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 405 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 415 11) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 405 10 ++ slice donor 415 11 = slice donor 405 21 := rfl

private theorem target_layout :
    slice target 433 10 ++ slice target 443 11 = slice target 433 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 405 21) (slice target 433 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 405 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 405 21) (relabel names.symm s) t) :
    Trace M limits (slice target 433 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end NormalizeSecond

namespace LogFirst

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  []

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_7", "candidate_vcat_2"),
   ("candidate_vlogsumexp_2", "candidate_vlogsumexp")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_7", "candidate_vlogsumexp_2"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 358 5) (slice target 363 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 363 6) (slice target 368 6) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 358 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 363 6) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 358 5 ++ slice donor 363 6 = slice donor 358 11 := rfl

private theorem target_layout :
    slice target 363 5 ++ slice target 368 6 = slice target 363 11 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 358 11) (slice target 363 11) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 358 11) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 358 11) (relabel names.symm s) t) :
    Trace M limits (slice target 363 11) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end LogFirst

namespace LogSecond

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r83_lane", "r87_lane"),
   ("r83_maximum", "r87_maximum"),
   ("r83_row_values", "r87_row_values"),
   ("r83_total", "r87_total"),
   ("r83_value", "r87_value"),
   ("r83_weights", "r87_weights"),
   ("r83_z", "r87_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_8", "candidate_vcat_3"),
   ("candidate_vlogsumexp_3", "candidate_vlogsumexp_1")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_8", "candidate_vlogsumexp_3"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 435 5) (slice target 467 5) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 440 6) (slice target 472 6) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 435 5) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 440 6) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 435 5 ++ slice donor 440 6 = slice donor 435 11 := rfl

private theorem target_layout :
    slice target 467 5 ++ slice target 472 6 = slice target 467 11 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 435 11) (slice target 467 11) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 435 11) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 435 11) (relabel names.symm s) t) :
    Trace M limits (slice target 467 11) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end LogSecond

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateNormalizationSource
