import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceBackwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 22000000
attribute [local irreducible] Transfers

private abbrev limits := WitnessInput.bounds
private abbrev target := Kernels.original.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

namespace Probabilities

private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev donor := local_mla_fa4_absorb_sink_dsink.SourceLayout.original

private def registerSwaps : List (RegName × RegName) :=
  []

private def regionSwaps : List (RegionName × RegionName) :=
  [("vto_copy_18", "vto_copy_14")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vadd_6", "vcat_4", "vsoftmax", "vto_copy_18",
   "vto_copy_23"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 307 10) (slice target 307 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 317 11) (slice target 317 11) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 307 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 317 11) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 307 10 ++ slice donor 317 11 = slice donor 307 21 := rfl

private theorem target_layout :
    slice target 307 10 ++ slice target 317 11 = slice target 307 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 307 21) (slice target 307 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 307 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 307 21) (relabel names.symm s) t) :
    Trace M limits (slice target 307 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Probabilities

namespace Projection

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.original.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r62_col", "r63_col"),
   ("r62_lane", "r63_lane"),
   ("r62_left", "r63_left"),
   ("r62_right", "r63_right"),
   ("r62_row", "r63_row"),
   ("r62_value", "r63_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["input1", "vmm_5", "vto_copy_6"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 328 3) (slice target 333 3) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 331 5) (slice target 336 5) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 328 3) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 331 5) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 328 3 ++ slice donor 331 5 = slice donor 328 8 := rfl

private theorem target_layout :
    slice target 333 3 ++ slice target 336 5 = slice target 333 8 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 328 8) (slice target 333 8) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 328 8) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 328 8) (relabel names.symm s) t) :
    Trace M limits (slice target 333 8) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Projection

namespace ScoreAdjoint

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.original.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r63_col", "r65_col"),
   ("r63_group", "r65_group"),
   ("r63_lane", "r65_lane"),
   ("r63_left", "r65_left"),
   ("r63_right", "r65_right"),
   ("r63_row", "r65_row"),
   ("r63_value", "r65_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vbmm_2", "vbmm_3")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vbmm_2", "vmm_3", "vmm_5"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 336 3) (slice target 345 3) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 339 1) (slice target 348 1) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 336 3) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 339 1) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 336 3 ++ slice donor 339 1 = slice donor 336 4 := rfl

private theorem target_layout :
    slice target 345 3 ++ slice target 348 1 = slice target 345 4 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 336 4) (slice target 345 4) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 336 4) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 336 4) (relabel names.symm s) t) :
    Trace M limits (slice target 345 4) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end ScoreAdjoint

namespace SoftmaxAdjoint

private abbrev former := local_mla_fa4_absorb_sink_dsink.BufferBounds.bounds
private abbrev donor := local_mla_fa4_absorb_sink_dsink.SourceLayout.original

private def registerSwaps : List (RegName × RegName) :=
  [("r66_dot_grad", "r68_dot_grad"),
   ("r66_lane", "r68_lane"),
   ("r66_row_grad", "r68_row_grad"),
   ("r66_row_values", "r68_row_values"),
   ("r66_value", "r68_value"),
   ("r66_weighted", "r68_weighted"),
   ("r66_z", "r68_z"),
   ("r67_value", "r69_value"),
   ("r67_z", "r69_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vsoftmax", "vsoftmax_backward_data", "vto_copy_25", "vto_copy_26"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 350 10) (slice target 359 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 360 5) (slice target 369 5) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 350 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 360 5) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 350 10 ++ slice donor 360 5 = slice donor 350 15 := rfl

private theorem target_layout :
    slice target 359 10 ++ slice target 369 5 = slice target 359 15 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 350 15) (slice target 359 15) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 350 15) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 350 15) (relabel names.symm s) t) :
    Trace M limits (slice target 359 15) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end SoftmaxAdjoint

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceBackwardSource
