import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_reuse_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateMaskSource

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
  [("r58_value", "r59_value"),
   ("r58_z", "r59_z"),
   ("r58_value", "r60_value"),
   ("r58_z", "r60_z"),
   ("r58_value", "r61_value"),
   ("r58_z", "r61_z"),
   ("r58_value", "r62_value"),
   ("r58_z", "r62_z"),
   ("r58_value", "r63_value"),
   ("r58_z", "r63_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_6", "candidate_vadd_7"),
   ("candidate_vbmm_2", "candidate_vadd_6")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vbmm_2", "candidate_vgt", "candidate_vmasked_fill_2",
   "candidate_vmul_20", "candidate_vsub_2"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 298 13) (slice target 307 13) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 311 9) (slice target 320 9) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 298 13) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 311 9) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 298 13 ++ slice donor 311 9 = slice donor 298 22 := rfl

private theorem target_layout :
    slice target 307 13 ++ slice target 320 9 = slice target 307 22 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 298 22) (slice target 307 22) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 298 22) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 298 22) (relabel names.symm s) t) :
    Trace M limits (slice target 307 22) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r71_value", "r77_value"),
   ("r71_z", "r77_z"),
   ("r72_value", "r78_value"),
   ("r72_z", "r78_z"),
   ("r73_value", "r79_value"),
   ("r73_z", "r79_z"),
   ("r74_value", "r80_value"),
   ("r74_z", "r80_z"),
   ("r75_value", "r81_value"),
   ("r75_z", "r81_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_7", "candidate_vadd_9"),
   ("candidate_vbmm_4", "candidate_vadd_8")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vbmm_4", "candidate_vgt_1", "candidate_vmasked_fill_3",
   "candidate_vmul_21", "candidate_vsub_3"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 364 13) (slice target 411 13) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 377 9) (slice target 424 9) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 364 13) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 377 9) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 364 13 ++ slice donor 377 9 = slice donor 364 22 := rfl

private theorem target_layout :
    slice target 411 13 ++ slice target 424 9 = slice target 411 22 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 364 22) (slice target 411 22) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 364 22) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 364 22) (relabel names.symm s) t) :
    Trace M limits (slice target 411 22) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_reuse_sink_dsink.CandidateMaskSource
