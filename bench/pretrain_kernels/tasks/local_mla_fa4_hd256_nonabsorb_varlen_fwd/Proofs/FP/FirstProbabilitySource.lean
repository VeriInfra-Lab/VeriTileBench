import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_fwd.Proofs.FP.ProjectionPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateFirstAttention
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.FirstProbabilitySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 10000000
set_option linter.unnecessarySimpa false
attribute [local irreducible] Transfers

abbrev limits := ProjectionPrefix.bounds
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev donor := local_mla_fa4_te_rope_thd_absorb_fwd.SourceLayout.candidateBody Bool.false
abbrev body := Kernels.candidate.surfaceBody
abbrev slice (code : List ComputeStmt) (offset count : Nat) := (code.drop offset).take count

private def registers : List (RegName × RegName) :=
  [("r69_z", "r70_z"),
   ("r69_value", "r70_value"),
   ("r70_z", "r71_z"),
   ("r70_value", "r71_value"),
   ("r71_z", "r72_z"),
   ("r71_value", "r72_value"),
   ("r72_z", "r73_z"),
   ("r72_value", "r73_value"),
   ("r73_z", "r74_z"),
   ("r73_lane", "r74_lane"),
   ("r73_row_values", "r74_row_values"),
   ("r73_maximum", "r74_maximum"),
   ("r73_weights", "r74_weights"),
   ("r73_total", "r74_total"),
   ("r73_value", "r74_value"),
   ("r74_z", "r75_z"),
   ("r74_value", "r75_value"),
   ("r74_total", "r73_total"),
   ("r75_value", "r69_value"),
   ("r74_maximum", "r73_maximum"),
   ("r74_weights", "r73_weights"),
   ("r74_row_values", "r73_row_values"),
   ("r74_lane", "r73_lane"),
   ("r75_z", "r69_z")]

private def regions : List (RegionName × RegionName) :=
  [("candidate_vadd_8", "candidate_vadd_6"),
   ("candidate_vsub_4", "candidate_vsub_6"),
   ("candidate_vmul_23", "candidate_vmul_21"),
   ("candidate_vto_copy_32", "candidate_vto_copy_24"),
   ("candidate_vto_copy_24", "candidate_vto_copy_32"),
   ("candidate_vsub_6", "candidate_vsub_4"),
   ("candidate_vadd_6", "candidate_vadd_8"),
   ("candidate_vmul_21", "candidate_vmul_23")]

def names : Renaming :=
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_8", "candidate_vsub_4", "candidate_vgt", "candidate_vmul_23", "candidate_vmasked_fill", "candidate_vsoftmax", "candidate_vto_copy_32"]

private theorem capacity (r : RegionName) (inside : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r inside)

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons head _ tail => exact .cons head tail

private theorem binding0 :
    ProgramCorrespondence names (slice donor 357 12) (slice body 357 12) := by
  prove_gradient_correspondence

private theorem safety0 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 357 12) := by
  prove_bound_transfer capacity

private theorem binding1 :
    ProgramCorrespondence names (slice donor 369 10) (slice body 369 10) := by
  prove_gradient_correspondence

private theorem safety1 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 369 10) := by
  prove_bound_transfer capacity

private theorem binding2 :
    ProgramCorrespondence names (slice donor 379 11) (slice body 379 11) := by
  prove_gradient_correspondence

private theorem safety2 (M : Algebra Word) :
    Transfers M former (sourceBounds names limits) (slice donor 379 11) := by
  prove_bound_transfer capacity

private theorem donorParts :
    slice donor 357 12 ++ (slice donor 369 10 ++ slice donor 379 11) = slice donor 357 33 := rfl

private theorem bodyParts :
    slice body 357 12 ++ (slice body 369 10 ++ slice body 379 11) = slice body 357 33 := rfl

attribute [local irreducible] relabel in
theorem transport (M : Algebra Word) (s t : State Word)
    (run : Trace M former (slice donor 357 33) (relabel names.symm s) t) :
    Trace M limits (slice body 357 33) s (relabel names t) := by
  have source : ProgramCorrespondence names (slice donor 357 33) (slice body 357 33) :=
    donorParts ▸ bodyParts ▸ join binding0 (join binding1 binding2)
  have safety : Transfers M former (sourceBounds names limits) (slice donor 357 33) :=
    donorParts ▸ append (safety0 M) (append (safety1 M) (safety2 M))
  exact source.transfer_trace M limits s t run.ran
    (trace M former (sourceBounds names limits) _ safety _ run.safe)

#axiomsClean transport

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.FirstProbabilitySource
