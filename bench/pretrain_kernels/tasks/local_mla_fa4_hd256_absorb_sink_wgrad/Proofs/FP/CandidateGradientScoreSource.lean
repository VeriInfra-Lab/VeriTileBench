import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScoreSource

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
  [("r58_col", "r91_col"),
   ("r58_group", "r91_group"),
   ("r58_lane", "r91_lane"),
   ("r58_left", "r91_left"),
   ("r58_right", "r91_right"),
   ("r58_row", "r91_row"),
   ("r58_value", "r91_value"),
   ("r59_value", "r92_value"),
   ("r59_z", "r92_z"),
   ("r60_value", "r93_value"),
   ("r60_z", "r93_z"),
   ("r61_value", "r94_value"),
   ("r61_z", "r94_z"),
   ("r62_value", "r95_value"),
   ("r62_z", "r95_z"),
   ("r63_value", "r96_value"),
   ("r63_z", "r96_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_10", "candidate_vadd_12"),
   ("candidate_vbmm_6", "candidate_vbmm_10"),
   ("candidate_vgt_2", "candidate_vgt_4"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_6"),
   ("candidate_vmul_22", "candidate_vmul_24"),
   ("candidate_vsub_4", "candidate_vsub_6"),
   ("candidate_vto_copy_35", "candidate_vto_copy_43"),
   ("candidate_vto_copy_36", "candidate_vto_copy_44")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vbmm_6", "candidate_vgt_2", "candidate_vmasked_fill_4",
   "candidate_vmul_22", "candidate_vsub_4", "candidate_vto_copy_35", "candidate_vto_copy_36"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 302 13) (slice target 481 13) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 315 13) (slice target 494 13) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 302 13) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 315 13) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 302 13 ++ slice donor 315 13 = slice donor 302 26 := rfl

private theorem target_layout :
    slice target 481 13 ++ slice target 494 13 = slice target 481 26 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 302 26) (slice target 481 26) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 302 26) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 302 26) (relabel names.symm s) t) :
    Trace M limits (slice target 481 26) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace Second

private abbrev former := local_mla_fa4_hd256_absorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_absorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r58_col", "r114_col"),
   ("r58_group", "r114_group"),
   ("r58_lane", "r114_lane"),
   ("r58_left", "r114_left"),
   ("r58_right", "r114_right"),
   ("r58_row", "r114_row"),
   ("r58_value", "r114_value"),
   ("r59_value", "r115_value"),
   ("r59_z", "r115_z"),
   ("r60_value", "r116_value"),
   ("r60_z", "r116_z"),
   ("r61_value", "r117_value"),
   ("r61_z", "r117_z"),
   ("r62_value", "r118_value"),
   ("r62_z", "r118_z"),
   ("r63_value", "r119_value"),
   ("r63_z", "r119_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_10", "candidate_vadd_13"),
   ("candidate_vbmm_6", "candidate_vbmm_15"),
   ("candidate_vgt_2", "candidate_vgt_5"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_7"),
   ("candidate_vmul_22", "candidate_vmul_30"),
   ("candidate_vsub_4", "candidate_vsub_10"),
   ("candidate_vto_copy_35", "candidate_vto_copy_52"),
   ("candidate_vto_copy_36", "candidate_vto_copy_53")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vbmm_6", "candidate_vgt_2", "candidate_vmasked_fill_4",
   "candidate_vmul_22", "candidate_vsub_4", "candidate_vto_copy_35", "candidate_vto_copy_36"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 302 13) (slice target 590 13) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 315 13) (slice target 603 13) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 302 13) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 315 13) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 302 13 ++ slice donor 315 13 = slice donor 302 26 := rfl

private theorem target_layout :
    slice target 590 13 ++ slice target 603 13 = slice target 590 26 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 302 26) (slice target 590 26) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 302 26) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 302 26) (relabel names.symm s) t) :
    Trace M limits (slice target 590 26) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidateGradientScoreSource
