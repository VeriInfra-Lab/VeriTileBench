import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.IO
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceOutputSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 3500000
attribute [local irreducible] Transfers

private abbrev limits := ExactPortBounds.bounds (IO.FP.io Word)
private abbrev target := Kernels.original.surfaceBody
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

namespace WeightOutput

private abbrev former := local_mla_fa4_hd256_absorb_sink_wgrad.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_wgrad.Kernels.original.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r71_col", "r67_col"),
   ("r71_group", "r67_group"),
   ("r71_lane", "r67_lane"),
   ("r71_left", "r67_left"),
   ("r71_right", "r67_right"),
   ("r71_row", "r67_row"),
   ("r71_value", "r67_value"),
   ("r72_value", "r68_value"),
   ("r72_z", "r68_z"),
   ("r73_col", "r69_col"),
   ("r73_lane", "r69_lane"),
   ("r73_left", "r69_left"),
   ("r73_right", "r69_right"),
   ("r73_row", "r69_row"),
   ("r73_value", "r69_value")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vcat_5", "vcat_4"),
   ("vmul_21", "vmul_20"),
   ("vto_copy_22", "vto_copy_20")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["out", "vbmm_2", "vbmm_4", "vcat_2",
   "vcat_5", "vmm_6", "vmul_21", "vto_copy_22"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 379 9) (slice target 359 9) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 388 12) (slice target 368 12) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 379 9) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 388 12) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 379 9 ++ slice donor 388 12 = slice donor 379 21 := rfl

private theorem target_layout :
    slice target 359 9 ++ slice target 368 12 = slice target 359 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 379 21) (slice target 359 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 379 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.original in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 379 21) (relabel names.symm s) t) :
    Trace M limits (slice target 359 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end WeightOutput

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceOutputSource
