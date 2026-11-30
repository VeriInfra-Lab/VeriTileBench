import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseRotaryAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceHeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceRotarySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace append)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open SparseCandidateHeadProjection (machine)

noncomputable section
set_option maxRecDepth 39000
set_option maxHeartbeats 9000000
attribute [local irreducible] Transfers relabel

private abbrev donor := CandidatePair.donorBody
private abbrev body := Kernels.original.surfaceBody
private abbrev former := CandidatePair.former
private abbrev limits := BufferBounds.bounds
private abbrev slice (xs : List ComputeStmt) (o n : Nat) := (xs.drop o).take n

private theorem join {names : Renaming} {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem adjacent (xs : List ComputeStmt) (o a b : Nat) :
    slice xs o a ++ slice xs (o+a) b = slice xs o (a+b) := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

namespace At533

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r135_z", "r103_z"), ("r135_lane", "r103_lane"), ("r135_value", "r103_value")]
  let mem : List (RegionName × RegionName) := [("candidate_vcat_8", "vadd_9"), ("candidate_vsum_3", "vsum_1")]
  let registers := regs ++ regs.map Prod.swap
  let regions := mem ++ mem.map Prod.swap
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName := ["candidate_vcat_8", "candidate_vsum_3"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bind0 : ProgramCorrespondence names (slice donor 687 6) (slice body 533 6) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 687 6) := by
  prove_bound_transfer capacity

theorem execute (rest : Algebra Word) (s : State Word)
    (x0 : MemoryAs s "vadd_9" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 533 6) s t ∧
      MemoryAs t "vsum_1" 16384 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨u, ran, w0⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage687.execute_zero rest seed
    (source_memory (names := names) (by decide +kernel) x0)
  have agreed : Trace (machine rest) former (slice donor 687 6) seed u :=
    Eq.mpr (congrArg (fun M => Trace M former (slice donor 687 6) seed u)
      (local_mla_fa4_hd256_absorb_dx.BackendAgreement.candidate_models (withBf16Add (withBf16Negate rest)))) ran
  exact ⟨relabel names u, bind0.transfer_trace (machine rest) limits s u agreed.ran
    (trace _ former _ _ (bounded0 (machine rest)) _ agreed.safe),
    target_memory (names := names) (by decide +kernel) w0⟩

#axiomsClean execute
end At533

namespace At547

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r138_z", "r106_z"), ("r138_value", "r106_value")]
  let mem : List (RegionName × RegionName) := [("candidate_vbmm_20", "vbmm_14"), ("candidate_vbmm_21", "vbmm_15"), ("candidate_vadd_14", "vadd_11")]
  let registers := regs ++ regs.map Prod.swap
  let regions := mem ++ mem.map Prod.swap
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName := ["candidate_vbmm_20", "candidate_vbmm_21", "candidate_vadd_14"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bind0 : ProgramCorrespondence names (slice donor 701 5) (slice body 547 5) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 701 5) := by
  prove_bound_transfer capacity

theorem execute (rest : Algebra Word) (s : State Word)
    (x0 : MemoryAs s "vbmm_14" 131072 (fun _ => bf plus16))
    (x1 : MemoryAs s "vbmm_15" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 547 5) s t ∧
      MemoryAs t "vadd_11" 131072 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨u, ran, w0⟩ := local_mla_fa4_absorb_dx.CandidateDense.Stage701.execute_zero rest seed
    (source_memory (names := names) (by decide +kernel) x0)
    (source_memory (names := names) (by decide +kernel) x1)
  exact ⟨relabel names u, bind0.transfer_trace (machine rest) limits s u ran.ran
    (trace _ former _ _ (bounded0 (machine rest)) _ ran.safe),
    target_memory (names := names) (by decide +kernel) w0⟩

#axiomsClean execute
end At547

namespace At557

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r139_z", "r108_z"), ("r139_value", "r108_value"), ("r140_z", "r109_z"), ("r140_value", "r109_value"), ("r141_z", "r110_z"), ("r141_value", "r110_value"), ("r142_z", "r111_z"), ("r142_value", "r111_value"), ("r143_z", "r112_z"), ("r143_value", "r112_value"), ("r144_z", "r113_z"), ("r144_value", "r113_value"), ("r145_z", "r114_z"), ("r145_value", "r114_value"), ("r146_z", "r115_z"), ("r146_value", "r115_value"), ("r147_z", "r116_z"), ("r147_value", "r116_value"), ("r148_z", "r117_z"), ("r148_value", "r117_value"), ("r149_z", "r118_z"), ("r149_value", "r118_value"), ("r150_z", "r119_z"), ("r150_value", "r119_value"), ("r151_z", "r120_z"), ("r151_value", "r120_value"), ("r152_z", "r121_z"), ("r152_value", "r121_value"), ("r153_z", "r122_z"), ("r153_value", "r122_value"), ("r154_z", "r123_z"), ("r154_value", "r123_value"), ("r155_z", "r124_z"), ("r155_value", "r124_value"), ("r156_z", "r125_z"), ("r156_value", "r125_value"), ("r157_z", "r126_z"), ("r157_value", "r126_value"), ("r158_z", "r127_z"), ("r158_value", "r127_value"), ("r159_z", "r128_z"), ("r159_value", "r128_value")]
  let mem : List (RegionName × RegionName) := [("candidate_vsum_3", "vsum_1"), ("candidate_vmul_33", "vmul_23"), ("candidate_vmul_34", "vmul_24"), ("candidate_vneg", "vneg"), ("candidate_vmul_35", "vmul_25"), ("candidate_vadd_15", "vadd_12"), ("candidate_vmul_36", "vmul_26"), ("candidate_vadd_16", "vadd_13"), ("candidate_vcat_7", "vadd_10"), ("candidate_vmul_37", "vmul_27"), ("candidate_vmul_38", "vmul_28"), ("candidate_vneg_1", "vneg_1"), ("candidate_vmul_39", "vmul_29"), ("candidate_vadd_17", "vadd_14"), ("candidate_vmul_40", "vmul_30"), ("candidate_vadd_18", "vadd_15"), ("candidate_vslice_backward", "vslice_backward_6"), ("candidate_vslice_backward_1", "vslice_backward_7"), ("candidate_vadd_19", "vadd_16"), ("candidate_vslice_backward_2", "vslice_backward_8"), ("candidate_vslice_backward_3", "vslice_backward_9"), ("candidate_vadd_20", "vadd_17"), ("candidate_vcat_11", "vcat_5")]
  let registers := regs ++ regs.map Prod.swap
  let regions := mem ++ mem.map Prod.swap
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName := ["candidate_vsum_3", "candidate_vmul_33", "candidate_vmul_34", "candidate_vneg", "candidate_vmul_35", "candidate_vadd_15", "candidate_vmul_36", "candidate_vadd_16", "candidate_vcat_7", "candidate_vmul_37", "candidate_vmul_38", "candidate_vneg_1", "candidate_vmul_39", "candidate_vadd_17", "candidate_vmul_40", "candidate_vadd_18", "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vadd_19", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vadd_20", "candidate_vcat_11"]

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem bind0 : ProgramCorrespondence names (slice donor 706 15) (slice body 557 15) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 706 15) := by
  prove_bound_transfer capacity

private theorem bind15 : ProgramCorrespondence names (slice donor 721 15) (slice body 572 15) := by
  prove_gradient_correspondence

private theorem bounded15 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 721 15) := by
  prove_bound_transfer capacity

private theorem bind30 : ProgramCorrespondence names (slice donor 736 15) (slice body 587 15) := by
  prove_gradient_correspondence

private theorem bounded30 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 736 15) := by
  prove_bound_transfer capacity

private theorem bind45 : ProgramCorrespondence names (slice donor 751 15) (slice body 602 15) := by
  prove_gradient_correspondence

private theorem bounded45 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 751 15) := by
  prove_bound_transfer capacity

private theorem bind60 : ProgramCorrespondence names (slice donor 766 15) (slice body 617 15) := by
  prove_gradient_correspondence

private theorem bounded60 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 766 15) := by
  prove_bound_transfer capacity

private theorem bind75 : ProgramCorrespondence names (slice donor 781 15) (slice body 632 15) := by
  prove_gradient_correspondence

private theorem bounded75 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 781 15) := by
  prove_bound_transfer capacity

private theorem bind90 : ProgramCorrespondence names (slice donor 796 15) (slice body 647 15) := by
  prove_gradient_correspondence

private theorem bounded90 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 796 15) := by
  prove_bound_transfer capacity

private theorem binding : ProgramCorrespondence names (slice donor 706 105) (slice body 557 105) := by
  have h15 := join (bind0) bind15
  rw [adjacent donor 706 15 15, adjacent body 557 15 15] at h15
  have h30 := join (h15) bind30
  rw [adjacent donor 706 30 15, adjacent body 557 30 15] at h30
  have h45 := join (h30) bind45
  rw [adjacent donor 706 45 15, adjacent body 557 45 15] at h45
  have h60 := join (h45) bind60
  rw [adjacent donor 706 60 15, adjacent body 557 60 15] at h60
  have h75 := join (h60) bind75
  rw [adjacent donor 706 75 15, adjacent body 557 75 15] at h75
  have h90 := join (h75) bind90
  rw [adjacent donor 706 90 15, adjacent body 557 90 15] at h90
  exact h90

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 706 105) := by
  have h15 := append (bounded0 M) (bounded15 M)
  rw [adjacent donor 706 15 15] at h15
  have h30 := append (h15) (bounded30 M)
  rw [adjacent donor 706 30 15] at h30
  have h45 := append (h30) (bounded45 M)
  rw [adjacent donor 706 45 15] at h45
  have h60 := append (h45) (bounded60 M)
  rw [adjacent donor 706 60 15] at h60
  have h75 := append (h60) (bounded75 M)
  rw [adjacent donor 706 75 15] at h75
  have h90 := append (h75) (bounded90 M)
  rw [adjacent donor 706 90 15] at h90
  exact h90

theorem execute (rest : Algebra Word) (s : State Word)
    (x0 : MemoryAs s "vsum_1" 16384 (fun _ => bf plus16))
    (x1 : MemoryAs s "vadd_10" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (machine rest) limits (slice body 557 105) s t ∧
      MemoryAs t "vadd_16" 16384 (fun _ => bf plus16) ∧
      MemoryAs t "vcat_5" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨u, ran, w0, w1⟩ := SparseRotaryAdjoints.rotate rest seed
    (source_memory (names := names) (by decide +kernel) x0)
    (source_memory (names := names) (by decide +kernel) x1)
  exact ⟨relabel names u, binding.transfer_trace (machine rest) limits s u ran.ran
    (trace _ former _ _ (bounds (machine rest)) _ ran.safe),
    target_memory (names := names) (by decide +kernel) w0, target_memory (names := names) (by decide +kernel) w1⟩

#axiomsClean execute
end At557

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceRotarySource
