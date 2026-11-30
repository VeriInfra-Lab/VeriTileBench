import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.ReferenceKeyRotation
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotarySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

abbrev limits := ProjectionPrefix.bounds
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.referenceBody Bool.false
abbrev oldBody := Kernels.original.surfaceBody
abbrev newBody := Kernels.candidate.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def swaps {α : Type} (pairs : List (α × α)) : List (α × α) :=
  pairs ++ pairs.map Prod.swap

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons head _ tail => exact .cons head tail


namespace CandidateQuery

private def registers : List (RegName × RegName) := swaps
  [("r58_z", "r48_z"), ("r58_value", "r48_value"),
   ("r59_z", "r49_z"), ("r59_value", "r49_value"),
   ("r60_z", "r50_z"), ("r60_value", "r50_value"),
   ("r61_z", "r51_z"), ("r61_value", "r51_value"),
   ("r62_z", "r52_z"), ("r62_value", "r52_value"),
   ("r63_z", "r53_z"), ("r63_value", "r53_value"),
   ("r64_z", "r54_z"), ("r64_value", "r54_value")]

private def regions : List (RegionName × RegionName) := swaps
  [("vmm_1", "candidate_vmm_1"),
   ("vto_copy_14", "candidate_vto_copy_14"),
   ("vto_copy_15", "candidate_vto_copy_15"),
   ("vmul_13", "candidate_vmul_13"),
   ("vmul_14", "candidate_vmul_14"),
   ("vmul_15", "candidate_vmul_15"),
   ("vmul_16", "candidate_vmul_16"),
   ("vsub_4", "candidate_vsub_4"),
   ("vadd_4", "candidate_vadd_4"),
   ("vcat_4", "candidate_vcat_4")]

def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vmm_1", "vto_copy_14", "vto_copy_15", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vsub_4", "vadd_4", "vcat_4"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    limits r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (limits p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding0 :
    ProgramCorrespondence names (slice oldBody 296 15) (slice newBody 250 15) := by
  prove_gradient_correspondence

private theorem safety0 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice oldBody 296 15) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice oldBody 311 10) (slice newBody 265 10) := by
  prove_gradient_correspondence

private theorem safety1 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice oldBody 311 10) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice oldBody 321 10) (slice newBody 275 10) := by
  prove_gradient_correspondence

private theorem safety2 (M : Algebra Word) :
    Transfers M limits (sourceBounds names limits) (slice oldBody 321 10) := by
  prove_bound_transfer capacity

private theorem fromParts :
    slice oldBody 296 15 ++ (slice oldBody 311 10 ++ slice oldBody 321 10) =
      slice oldBody 296 35 := rfl

private theorem toParts :
    slice newBody 250 15 ++ (slice newBody 265 10 ++ slice newBody 275 10) =
      slice newBody 250 35 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (run : Trace M limits (slice oldBody 296 35) (relabel names.symm s) t) :
    Trace M limits (slice newBody 250 35) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice oldBody 296 35) (slice newBody 250 35) :=
    fromParts ▸ toParts ▸ join binding0 (join binding1 binding2)
  have safety : Transfers M limits (sourceBounds names limits) (slice oldBody 296 35) :=
    fromParts ▸ append (safety0 M) (append (safety1 M) (safety2 M))
  exact source.transfer_trace M limits s t run.ran
    (trace M limits (sourceBounds names limits) _ safety _ run.safe)

#axiomsClean transport

end CandidateQuery


namespace ReferenceKey

private def registers : List (RegName × RegName) :=
  [("r68_z", "r65_z"), ("r68_value", "r65_value"),
   ("r69_z", "r66_z"), ("r69_value", "r66_value"),
   ("r70_z", "r67_z"), ("r70_value", "r67_value"),
   ("r71_z", "r68_z"), ("r71_value", "r68_value"),
   ("r72_z", "r69_z"), ("r72_value", "r69_value"),
   ("r73_z", "r70_z"), ("r73_value", "r70_value"),
   ("r74_z", "r71_z"), ("r74_value", "r71_value"),
   ("r65_z", "r74_z"), ("r65_value", "r74_value"),
   ("r66_z", "r72_z"), ("r66_value", "r72_value"),
   ("r67_z", "r73_z"), ("r67_value", "r73_value")]

private def regions : List (RegionName × RegionName) := swaps
  [("vto_copy_17", "vto_copy_14"),
   ("vto_copy_18", "vto_copy_15"),
   ("vmul_21", "vmul_17"),
   ("vmul_22", "vmul_18"),
   ("vmul_23", "vmul_19"),
   ("vmul_24", "vmul_20"),
   ("vadd_6", "vadd_5"),
   ("vcat_6", "vcat_5")]

def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vmm_2", "vto_copy_17", "vto_copy_18", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vsub_5", "vadd_6", "vcat_6"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding0 :
    ProgramCorrespondence names (slice donor 344 15) (slice oldBody 331 15) := by
  prove_gradient_correspondence

private theorem safety0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 344 15) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donor 359 10) (slice oldBody 346 10) := by
  prove_gradient_correspondence

private theorem safety1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 359 10) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donor 369 10) (slice oldBody 356 10) := by
  prove_gradient_correspondence

private theorem safety2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 369 10) := by
  prove_bound_transfer capacity

private theorem fromParts :
    slice donor 344 15 ++ (slice donor 359 10 ++ slice donor 369 10) =
      slice donor 344 35 := rfl

private theorem toParts :
    slice oldBody 331 15 ++ (slice oldBody 346 10 ++ slice oldBody 356 10) =
      slice oldBody 331 35 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (run : Trace M former (slice donor 344 35) (relabel names.symm s) t) :
    Trace M limits (slice oldBody 331 35) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 344 35) (slice oldBody 331 35) :=
    fromParts ▸ toParts ▸ join binding0 (join binding1 binding2)
  have safety : Transfers M former (sourceBounds names limits) (slice donor 344 35) :=
    fromParts ▸ append (safety0 M) (append (safety1 M) (safety2 M))
  exact source.transfer_trace M limits s t run.ran
    (trace M former (sourceBounds names limits) _ safety _ run.safe)

#axiomsClean transport

end ReferenceKey


namespace CandidateKey

private def registers : List (RegName × RegName) := swaps
  [("r68_z", "r55_z"), ("r68_value", "r55_value"),
   ("r69_z", "r56_z"), ("r69_value", "r56_value"),
   ("r70_z", "r57_z"), ("r70_value", "r57_value"),
   ("r71_z", "r58_z"), ("r71_value", "r58_value"),
   ("r72_z", "r59_z"), ("r72_value", "r59_value"),
   ("r73_z", "r60_z"), ("r73_value", "r60_value"),
   ("r74_z", "r61_z"), ("r74_value", "r61_value")]

private def regions : List (RegionName × RegionName) := swaps
  [("vmm_2", "candidate_vmm_2"),
   ("vto_copy_17", "candidate_vto_copy_14"),
   ("vto_copy_18", "candidate_vto_copy_15"),
   ("vmul_21", "candidate_vmul_17"),
   ("vmul_22", "candidate_vmul_18"),
   ("vmul_23", "candidate_vmul_19"),
   ("vmul_24", "candidate_vmul_20"),
   ("vsub_5", "candidate_vsub_5"),
   ("vadd_6", "candidate_vadd_5"),
   ("vcat_6", "candidate_vcat_5")]

def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vmm_2", "vto_copy_17", "vto_copy_18", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vsub_5", "vadd_6", "vcat_6"]

private theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem binding0 :
    ProgramCorrespondence names (slice donor 344 15) (slice newBody 285 15) := by
  prove_gradient_correspondence

private theorem safety0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 344 15) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donor 359 10) (slice newBody 300 10) := by
  prove_gradient_correspondence

private theorem safety1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 359 10) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donor 369 10) (slice newBody 310 10) := by
  prove_gradient_correspondence

private theorem safety2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 369 10) := by
  prove_bound_transfer capacity

private theorem fromParts :
    slice donor 344 15 ++ (slice donor 359 10 ++ slice donor 369 10) =
      slice donor 344 35 := rfl

private theorem toParts :
    slice newBody 285 15 ++ (slice newBody 300 10 ++ slice newBody 310 10) =
      slice newBody 285 35 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (run : Trace M former (slice donor 344 35) (relabel names.symm s) t) :
    Trace M limits (slice newBody 285 35) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 344 35) (slice newBody 285 35) :=
    fromParts ▸ toParts ▸ join binding0 (join binding1 binding2)
  have safety : Transfers M former (sourceBounds names limits) (slice donor 344 35) :=
    fromParts ▸ append (safety0 M) (append (safety1 M) (safety2 M))
  exact source.transfer_trace M limits s t run.ran
    (trace M former (sourceBounds names limits) _ safety _ run.safe)

#axiomsClean transport

end CandidateKey


end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.RotarySource

