import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_fwd.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_dsink.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScoreSource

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

namespace Heads

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r53_value", "r54_value"),
   ("r53_z", "r54_z"),
   ("r53_value", "r55_value"),
   ("r53_z", "r55_z"),
   ("r53_value", "r56_value"),
   ("r53_z", "r56_z"),
   ("r53_value", "r57_value"),
   ("r53_z", "r57_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vbmm", "candidate_vbmm_4"),
   ("candidate_vcat_2", "candidate_vcat_5"),
   ("candidate_vcat_3", "candidate_vcat_6"),
   ("candidate_vto_copy_22", "candidate_vto_copy_35"),
   ("candidate_vto_copy_23", "candidate_vto_copy_36")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm", "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2",
   "candidate_vcat_3", "candidate_vmm_1", "candidate_vto_copy_22", "candidate_vto_copy_23"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 274 10) (slice target 282 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 284 10) (slice target 292 10) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 274 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 284 10) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 274 10 ++ slice donor 284 10 = slice donor 274 20 := rfl

private theorem target_layout :
    slice target 282 10 ++ slice target 292 10 = slice target 282 20 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 274 20) (slice target 282 20) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 274 20) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 274 20) (relabel names.symm s) t) :
    Trace M limits (slice target 282 20) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Heads

namespace First

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_fwd.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_fwd.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r57_col", "r58_col"),
   ("r57_group", "r58_group"),
   ("r57_lane", "r58_lane"),
   ("r57_left", "r58_left"),
   ("r57_right", "r58_right"),
   ("r57_row", "r58_row"),
   ("r57_value", "r58_value"),
   ("r57_value", "r59_value"),
   ("r58_z", "r59_z"),
   ("r57_value", "r60_value"),
   ("r58_z", "r60_z"),
   ("r57_value", "r61_value"),
   ("r58_z", "r61_z"),
   ("r57_value", "r62_value"),
   ("r58_z", "r62_z"),
   ("r57_value", "r63_value"),
   ("r58_z", "r63_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_6", "candidate_vadd_10"),
   ("candidate_vbmm_2", "candidate_vbmm_6"),
   ("candidate_vgt", "candidate_vgt_2"),
   ("candidate_vmasked_fill_2", "candidate_vmasked_fill_4"),
   ("candidate_vmul_20", "candidate_vmul_22"),
   ("candidate_vsub_2", "candidate_vsub_4"),
   ("candidate_vto_copy_22", "candidate_vto_copy_35"),
   ("candidate_vto_copy_23", "candidate_vto_copy_36")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_6", "candidate_vbmm_2", "candidate_vgt", "candidate_vmasked_fill_2",
   "candidate_vmul_20", "candidate_vsub_2", "candidate_vto_copy_22", "candidate_vto_copy_23"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 294 4) (slice target 302 4) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 298 22) (slice target 306 22) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 294 4) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 298 22) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 294 4 ++ slice donor 298 22 = slice donor 294 26 := rfl

private theorem target_layout :
    slice target 302 4 ++ slice target 306 22 = slice target 302 26 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 294 26) (slice target 302 26) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 294 26) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 294 26) (relabel names.symm s) t) :
    Trace M limits (slice target 302 26) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end First

namespace NormalizeFirst

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r63_value", "r64_value"),
   ("r63_z", "r64_z"),
   ("r63_value", "r65_value"),
   ("r63_z", "r65_z"),
   ("r65_lane", "r66_lane"),
   ("r65_maximum", "r66_maximum"),
   ("r65_row_values", "r66_row_values"),
   ("r65_total", "r66_total"),
   ("r63_value", "r66_value"),
   ("r65_weights", "r66_weights"),
   ("r63_z", "r66_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_4", "candidate_vcat_7"),
   ("candidate_vmasked_fill_2", "candidate_vmasked_fill_4"),
   ("candidate_vsoftmax", "candidate_vsoftmax_2"),
   ("candidate_vto_copy_25", "candidate_vto_copy_37")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_4", "candidate_vmasked_fill_2", "candidate_vsoftmax", "candidate_vto_copy_18",
   "candidate_vto_copy_25"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 320 10) (slice target 328 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 330 11) (slice target 338 11) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 320 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 330 11) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 320 10 ++ slice donor 330 11 = slice donor 320 21 := rfl

private theorem target_layout :
    slice target 328 10 ++ slice target 338 11 = slice target 328 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 320 21) (slice target 328 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 320 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 320 21) (relabel names.symm s) t) :
    Trace M limits (slice target 328 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end NormalizeFirst

namespace Second

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r66_value", "r70_value"),
   ("r66_z", "r70_z"),
   ("r67_value", "r71_value"),
   ("r67_z", "r71_z"),
   ("r68_col", "r72_col"),
   ("r68_group", "r72_group"),
   ("r68_lane", "r72_lane"),
   ("r68_left", "r72_left"),
   ("r68_right", "r72_right"),
   ("r68_row", "r72_row"),
   ("r68_value", "r72_value"),
   ("r69_value", "r73_value"),
   ("r69_z", "r73_z"),
   ("r66_value", "r74_value"),
   ("r66_z", "r74_z"),
   ("r67_value", "r75_value"),
   ("r67_z", "r75_z"),
   ("r68_value", "r76_value"),
   ("r72_z", "r76_z"),
   ("r69_value", "r77_value"),
   ("r69_z", "r77_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vadd_7", "candidate_vadd_11"),
   ("candidate_vbmm_4", "candidate_vbmm_8"),
   ("candidate_vcat_2", "candidate_vcat_5"),
   ("candidate_vcat_3", "candidate_vcat_6"),
   ("candidate_vgt_1", "candidate_vgt_3"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5"),
   ("candidate_vmul_21", "candidate_vmul_23"),
   ("candidate_vsub_3", "candidate_vsub_5"),
   ("candidate_vto_copy_27", "candidate_vto_copy_39"),
   ("candidate_vto_copy_28", "candidate_vto_copy_40")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vadd_7", "candidate_vbmm_4", "candidate_vcat_2", "candidate_vcat_3",
   "candidate_vgt_1", "candidate_vmasked_fill_3", "candidate_vmul_21", "candidate_vsub_3",
   "candidate_vto_copy_27", "candidate_vto_copy_28"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 341 14) (slice target 369 14) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 355 22) (slice target 383 22) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 341 14) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 355 22) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 341 14 ++ slice donor 355 22 = slice donor 341 36 := rfl

private theorem target_layout :
    slice target 369 14 ++ slice target 383 22 = slice target 369 36 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 341 36) (slice target 369 36) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 341 36) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 341 36) (relabel names.symm s) t) :
    Trace M limits (slice target 369 36) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end Second

namespace NormalizeSecond

private abbrev former := local_mla_fa4_hd256_nonabsorb_sink_dsink.WitnessInput.bounds
private abbrev donor := local_mla_fa4_hd256_nonabsorb_sink_dsink.Kernels.candidate.surfaceBody

private def registerSwaps : List (RegName × RegName) :=
  [("r74_value", "r78_value"),
   ("r74_z", "r78_z"),
   ("r75_value", "r79_value"),
   ("r75_z", "r79_z"),
   ("r76_lane", "r80_lane"),
   ("r76_maximum", "r80_maximum"),
   ("r76_row_values", "r80_row_values"),
   ("r76_total", "r80_total"),
   ("r76_value", "r80_value"),
   ("r76_weights", "r80_weights"),
   ("r76_z", "r80_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("candidate_vcat_5", "candidate_vcat_8"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5"),
   ("candidate_vsoftmax_1", "candidate_vsoftmax_3"),
   ("candidate_vto_copy_29", "candidate_vto_copy_41")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vcat_5", "candidate_vmasked_fill_3", "candidate_vsoftmax_1", "candidate_vto_copy_18",
   "candidate_vto_copy_29"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r member)

private theorem binding₁ :
    ProgramCorrespondence names (slice donor 377 10) (slice target 405 10) := by
  prove_reduction_correspondence

private theorem binding₂ :
    ProgramCorrespondence names (slice donor 387 11) (slice target 415 11) := by
  prove_reduction_correspondence

private theorem bounded₁ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 377 10) := by
  prove_bound_transfer capacity

private theorem bounded₂ (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 387 11) := by
  prove_bound_transfer capacity

private theorem donor_layout :
    slice donor 377 10 ++ slice donor 387 11 = slice donor 377 21 := rfl

private theorem target_layout :
    slice target 405 10 ++ slice target 415 11 = slice target 405 21 := rfl

private theorem binding :
    ProgramCorrespondence names (slice donor 377 21) (slice target 405 21) :=
  donor_layout ▸ target_layout ▸ join binding₁ binding₂

private theorem bounded (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 377 21) :=
  donor_layout ▸ append (bounded₁ M) (bounded₂ M)

attribute [local irreducible] relabel Kernels.candidate in
theorem transport (M : Algebra Word) (s t : State Word)
    (old : Trace M former (slice donor 377 21) (relabel names.symm s) t) :
    Trace M limits (slice target 405 21) s (relabel names t) := by
  have safe := trace M former (sourceBounds names limits) _ (bounded M) _ old.safe
  exact binding.transfer_trace M limits s t old.ran safe

#axiomsClean transport
end NormalizeSecond

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_dsink.CandidateScoreSource
