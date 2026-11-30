import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.TailBindings

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 11000000
attribute [local irreducible] Transfers

abbrev former := local_mla_fa4_hd256_nonabsorb_sink_wgrad.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
private abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (next : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact next
  | cons step _ ih => exact .cons step ih

namespace Original

private abbrev reference := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.original.surfaceBody
private abbrev proposed := Kernels.original.surfaceBody

def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r71_row", "r67_row"),
     ("r71_col", "r67_col"),
     ("r71_lane", "r67_lane"),
     ("r71_group", "r67_group"),
     ("r71_left", "r67_left"),
     ("r71_right", "r67_right"),
     ("r71_value", "r67_value"),
     ("r72_z", "r68_z"),
     ("r72_value", "r68_value"),
     ("r73_row", "r69_row"),
     ("r73_col", "r69_col"),
     ("r73_lane", "r69_lane"),
     ("r73_left", "r69_left"),
     ("r73_right", "r69_right"),
     ("r73_value", "r69_value")]
  let ports : List (RegionName × RegionName) :=
    [("vmul_21", "vmul_20"),
     ("vcat_5", "vcat_4"),
     ("vto_copy_22", "vto_copy_20")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    ports.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["vcat_2", "vmul_21", "vbmm_4", "vbmm_2", "vcat_5", "vto_copy_22", "vmm_6", "out"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true) r member)

private theorem source0 : ProgramCorrespondence names (slice reference 379 9) (slice proposed 359 9) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 379 9) := by
  prove_bound_transfer capacity

private theorem source1 : ProgramCorrespondence names (slice reference 388 12) (slice proposed 368 12) := by
  prove_gradient_correspondence

private theorem bounded1 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 388 12) := by
  prove_bound_transfer capacity

private theorem formerCode : (slice reference 379 9) ++ (slice reference 388 12) = reference.drop 379 := rfl
private theorem limitsCode : (slice proposed 359 9) ++ (slice proposed 368 12) = proposed.drop 359 := rfl

private theorem fullSource : ProgramCorrespondence names (reference.drop 379) (proposed.drop 359) := by
  rw [← formerCode, ← limitsCode]
  exact join source0 (source1)

private theorem fullBounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (reference.drop 379) := by
  rw [← formerCode]
  exact append (bounded0 M) (bounded1 M)

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (reference.drop 379) (relabel names.symm s) t) :
    Trace M limits (proposed.drop 359) s (relabel names t) :=
  fullSource.transfer_trace M _ s t ran.ran (trace M former _ _ (fullBounds M) _ ran.safe)

#axiomsClean transfer
end Original

namespace Candidate

private abbrev reference := local_mla_fa4_hd256_nonabsorb_sink_wgrad.Kernels.candidate.surfaceBody
private abbrev proposed := Kernels.candidate.surfaceBody

def names : Renaming :=
  let registers : List (RegName × RegName) :=
    [("r99_z", "r91_z"),
     ("r99_z", "r107_z"),
     ("r99_value", "r91_value"),
     ("r99_value", "r107_value"),
     ("r100_z", "r92_z"),
     ("r100_z", "r108_z"),
     ("r100_value", "r92_value"),
     ("r100_value", "r108_value"),
     ("r101_z", "r93_z"),
     ("r101_value", "r93_value"),
     ("r102_z", "r94_z"),
     ("r102_value", "r94_value"),
     ("r103_z", "r95_z"),
     ("r103_value", "r95_value"),
     ("r104_row", "r96_row"),
     ("r104_col", "r96_col"),
     ("r104_lane", "r96_lane"),
     ("r104_group", "r96_group"),
     ("r104_left", "r96_left"),
     ("r104_right", "r96_right"),
     ("r104_value", "r96_value"),
     ("r105_row", "r97_row"),
     ("r105_col", "r97_col"),
     ("r105_lane", "r97_lane"),
     ("r105_group", "r97_group"),
     ("r105_left", "r97_left"),
     ("r105_right", "r97_right"),
     ("r105_value", "r97_value"),
     ("r106_z", "r98_z"),
     ("r106_value", "r98_value")]
  let ports : List (RegionName × RegionName) :=
    [("candidate_vslice_backward_4", "candidate_vslice_backward_2"),
     ("candidate_vslice_backward_4", "candidate_vslice_backward_1"),
     ("candidate_vslice_backward_4", "candidate_vslice_backward"),
     ("candidate_vslice_backward_4", "candidate_vslice_backward_6"),
     ("candidate_vto_copy_34", "candidate_vto_copy_30"),
     ("candidate_vslice_backward_5", "candidate_vslice_backward_3"),
     ("candidate_vslice_backward_5", "candidate_vslice_backward_7"),
     ("candidate_vto_copy_22", "candidate_vto_copy_20")]
  ⟨registers.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _),
    ports.foldl (fun acc pair => acc.trans (Equiv.swap pair.1 pair.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["candidate_vbmm_9", "candidate_vslice_backward_4", "candidate_vslice_backward_1", "candidate_vadd_8", "candidate_vbmm_11", "candidate_vto_copy_34", "candidate_vslice_backward_5", "candidate_vslice_backward_2", "candidate_vadd_9", "candidate_vto_copy_22", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vslice_backward_6", "candidate_vslice_backward_7", "candidate_vadd_10", "out"]

private theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true) r member)

private theorem source0 : ProgramCorrespondence names (slice reference 515 10) (slice proposed 475 10) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 515 10) := by
  prove_bound_transfer capacity

private theorem source1 : ProgramCorrespondence names (slice reference 525 15) (slice proposed 485 15) := by
  prove_gradient_correspondence

private theorem bounded1 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 525 15) := by
  prove_bound_transfer capacity

private theorem source2 : ProgramCorrespondence names (slice reference 540 13) (slice proposed 500 13) := by
  prove_gradient_correspondence

private theorem bounded2 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 540 13) := by
  prove_bound_transfer capacity

private theorem source3 : ProgramCorrespondence names (slice reference 553 14) (slice proposed 513 14) := by
  prove_gradient_correspondence

private theorem bounded3 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice reference 553 14) := by
  prove_bound_transfer capacity

private theorem formerCode : slice reference 515 10 ++ (slice reference 525 15 ++ (slice reference 540 13 ++ slice reference 553 14)) = reference.drop 515 := rfl
private theorem limitsCode : slice proposed 475 10 ++ (slice proposed 485 15 ++ (slice proposed 500 13 ++ slice proposed 513 14)) = proposed.drop 475 := rfl

private theorem fullSource : ProgramCorrespondence names (reference.drop 515) (proposed.drop 475) := by
  rw [← formerCode, ← limitsCode]
  exact join source0 (join source1 (join source2 (source3)))

private theorem fullBounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (reference.drop 515) := by
  rw [← formerCode]
  exact append (bounded0 M) (append (bounded1 M) (append (bounded2 M) (bounded3 M)))

theorem transfer (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (reference.drop 515) (relabel names.symm s) t) :
    Trace M limits (proposed.drop 475) s (relabel names t) :=
  fullSource.transfer_trace M _ s t ran.ran (trace M former _ _ (fullBounds M) _ ran.safe)

#axiomsClean transfer
end Candidate

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_wgrad.TailBindings
