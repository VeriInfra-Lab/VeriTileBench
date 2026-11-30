import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseTraceSlice
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.CandidatePair

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)

noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000
attribute [local irreducible] relabel Transfers

def names : Renaming :=
  let registers : List (RegName × RegName) := [("r160_z","r129_z"), ("r160_value","r129_value"), ("r161_z","r130_z"), ("r161_value","r130_value"), ("r162_z","r131_z"), ("r162_value","r131_value"), ("r163_z","r132_z"), ("r163_value","r132_value"), ("r164_z","r133_z"), ("r164_lane","r133_lane"), ("r164_value","r133_value"), ("r165_z","r134_z"), ("r165_value","r134_value"), ("r166_z","r135_z"), ("r166_value","r135_value"), ("r167_z","r136_z"), ("r167_value","r136_value"), ("r168_z","r137_z"), ("r168_value","r137_value"), ("r169_z","r138_z"), ("r169_value","r138_value"), ("r170_z","r139_z"), ("r170_value","r139_value"), ("r171_z","r140_z"), ("r171_value","r140_value"), ("r172_z","r141_z"), ("r172_value","r141_value"), ("r173_z","r142_z"), ("r173_value","r142_value"), ("r174_z","r143_z"), ("r174_value","r143_value"), ("r175_row","r144_row"), ("r175_col","r144_col"), ("r175_lane","r144_lane"), ("r175_left","r144_left"), ("r175_right","r144_right"), ("r175_value","r144_value"), ("r176_row","r145_row"), ("r176_col","r145_col"), ("r176_lane","r145_lane"), ("r176_left","r145_left"), ("r176_right","r145_right"), ("r176_value","r145_value"), ("r177_z","r146_z"), ("r177_value","r146_value"), ("r178_z","r147_z"), ("r178_value","r147_value"), ("r179_z","r148_z"), ("r179_value","r148_value"), ("r180_z","r149_z"), ("r180_value","r149_value"), ("r181_z","r150_z"), ("r181_lane","r150_lane"), ("r181_value","r150_value"), ("r182_z","r151_z"), ("r182_value","r151_value"), ("r183_z","r152_z"), ("r183_value","r152_value"), ("r184_z","r153_z"), ("r184_value","r153_value"), ("r185_z","r154_z"), ("r185_value","r154_value"), ("r186_z","r155_z"), ("r186_value","r155_value"), ("r187_z","r156_z"), ("r187_value","r156_value"), ("r188_z","r157_z"), ("r188_value","r157_value"), ("r189_z","r158_z"), ("r189_value","r158_value"), ("r190_z","r159_z"), ("r190_value","r159_value"), ("r191_row","r160_row"), ("r191_col","r160_col"), ("r191_lane","r160_lane"), ("r191_left","r160_left"), ("r191_right","r160_right"), ("r191_value","r160_value"), ("r192_z","r161_z"), ("r192_value","r161_value"), ("r129_z","r160_z"), ("r131_z","r162_z"), ("r131_value","r162_value"), ("r132_z","r163_z"), ("r132_value","r163_value"), ("r133_z","r164_z"), ("r133_lane","r164_lane"), ("r133_value","r164_value"), ("r134_z","r165_z"), ("r134_value","r165_value"), ("r135_z","r166_z"), ("r135_value","r166_value"), ("r136_z","r167_z"), ("r136_value","r167_value"), ("r137_z","r168_z"), ("r137_value","r168_value"), ("r138_z","r169_z"), ("r138_value","r169_value"), ("r139_z","r170_z"), ("r139_value","r170_value"), ("r140_z","r171_z"), ("r140_value","r171_value"), ("r141_z","r172_z"), ("r141_value","r172_value"), ("r142_z","r173_z"), ("r142_value","r173_value"), ("r143_z","r174_z"), ("r143_value","r174_value"), ("r144_row","r175_row"), ("r144_col","r175_col"), ("r144_lane","r175_lane"), ("r144_left","r175_left"), ("r144_right","r175_right"), ("r144_value","r175_value"), ("r145_row","r176_row"), ("r145_col","r176_col"), ("r145_lane","r176_lane"), ("r145_left","r176_left"), ("r145_right","r176_right"), ("r145_value","r176_value"), ("r146_z","r177_z"), ("r146_value","r177_value"), ("r147_z","r178_z"), ("r147_value","r178_value"), ("r148_z","r179_z"), ("r148_value","r179_value"), ("r149_z","r180_z"), ("r149_value","r180_value"), ("r150_z","r181_z"), ("r150_lane","r181_lane"), ("r150_value","r181_value"), ("r151_z","r182_z"), ("r151_value","r182_value"), ("r152_z","r183_z"), ("r152_value","r183_value"), ("r153_z","r184_z"), ("r153_value","r184_value"), ("r154_z","r185_z"), ("r154_value","r185_value"), ("r155_z","r186_z"), ("r155_value","r186_value"), ("r156_z","r187_z"), ("r156_value","r187_value"), ("r157_z","r188_z"), ("r157_value","r188_value"), ("r158_z","r189_z"), ("r158_value","r189_value"), ("r159_z","r190_z"), ("r159_value","r190_value"), ("r160_row","r191_row"), ("r160_col","r191_col"), ("r160_lane","r191_lane"), ("r160_left","r191_left"), ("r160_right","r191_right"), ("r129_value","r191_value"), ("r130_z","r192_z"), ("r130_value","r192_value")]
  let regionNames : List (String × String) := [("candidate_vadd_14","vselect_backward"), ("candidate_vto_copy_52","vto_copy_32"), ("candidate_vto_copy_4","vto_copy_4"), ("candidate_vmul_41","vmul_31"), ("candidate_vto_copy_18","vto_copy_18"), ("candidate_vmul_42","vmul_32"), ("candidate_vrsqrt_1","vrsqrt_1"), ("candidate_vmul_43","vmul_33"), ("candidate_vsum_4","vsum_2"), ("candidate_vpow_3","vpow_3"), ("candidate_vmul_44","vmul_34"), ("candidate_vmul_45","vmul_35"), ("candidate_vdiv","vdiv"), ("candidate_vpow_4","vpow_4"), ("candidate_vmul_46","vmul_36"), ("candidate_vmul_47","vmul_37"), ("candidate_vadd_21","vadd_18"), ("candidate_vto_copy_53","vto_copy_33"), ("candidate_vadd_19","vadd_16"), ("candidate_vcat_12","vcat_6"), ("candidate_vto_copy_3","vto_copy_3"), ("candidate_vmm_9","vmm_5"), ("candidate_vcat_11","vcat_5"), ("candidate_vto_copy_2","vto_copy_2"), ("candidate_vmm_10","vmm_6"), ("candidate_vto_copy_54","vto_copy_34"), ("candidate_vto_copy_1","vto_copy_1"), ("candidate_vmul_48","vmul_38"), ("candidate_vto_copy_16","vto_copy_16"), ("candidate_vmul_49","vmul_39"), ("candidate_vrsqrt","vrsqrt"), ("candidate_vmul_50","vmul_40"), ("candidate_vsum_5","vsum_3"), ("candidate_vpow_5","vpow_5"), ("candidate_vmul_51","vmul_41"), ("candidate_vmul_52","vmul_42"), ("candidate_vdiv_1","vdiv_1"), ("candidate_vpow_6","vpow_6"), ("candidate_vmul_53","vmul_43"), ("candidate_vmul_54","vmul_44"), ("candidate_vadd_22","vadd_19"), ("candidate_vto_copy_55","vto_copy_35"), ("candidate_vto_copy","vto_copy"), ("candidate_vmm_11","vmm_7"), ("candidate_vadd_23","vadd_20"), ("vselect_backward","candidate_vadd_14"), ("vto_copy_32","candidate_vto_copy_52"), ("vto_copy_4","candidate_vto_copy_4"), ("vmul_31","candidate_vmul_41"), ("vto_copy_18","candidate_vto_copy_18"), ("vmul_32","candidate_vmul_42"), ("vrsqrt_1","candidate_vrsqrt_1"), ("vmul_33","candidate_vmul_43"), ("vsum_2","candidate_vsum_4"), ("vpow_3","candidate_vpow_3"), ("vmul_34","candidate_vmul_44"), ("vmul_35","candidate_vmul_45"), ("vdiv","candidate_vdiv"), ("vpow_4","candidate_vpow_4"), ("vmul_36","candidate_vmul_46"), ("vmul_37","candidate_vmul_47"), ("vadd_18","candidate_vadd_21"), ("vto_copy_33","candidate_vto_copy_53"), ("vadd_16","candidate_vadd_19"), ("vcat_6","candidate_vcat_12"), ("vto_copy_3","candidate_vto_copy_3"), ("vmm_5","candidate_vmm_9"), ("vcat_5","candidate_vcat_11"), ("vto_copy_2","candidate_vto_copy_2"), ("vmm_6","candidate_vmm_10"), ("vto_copy_34","candidate_vto_copy_54"), ("vto_copy_1","candidate_vto_copy_1"), ("vmul_38","candidate_vmul_48"), ("vto_copy_16","candidate_vto_copy_16"), ("vmul_39","candidate_vmul_49"), ("vrsqrt","candidate_vrsqrt"), ("vmul_40","candidate_vmul_50"), ("vsum_3","candidate_vsum_5"), ("vpow_5","candidate_vpow_5"), ("vmul_41","candidate_vmul_51"), ("vmul_42","candidate_vmul_52"), ("vdiv_1","candidate_vdiv_1"), ("vpow_6","candidate_vpow_6"), ("vmul_43","candidate_vmul_53"), ("vmul_44","candidate_vmul_54"), ("vadd_19","candidate_vadd_22"), ("vto_copy_35","candidate_vto_copy_55"), ("vto_copy","candidate_vto_copy"), ("vmm_7","candidate_vmm_11"), ("vadd_20","candidate_vadd_23")]
  let regions : List (RegionName × RegionName) := regionNames.map (fun (a,b) => (⟨a⟩,⟨b⟩))
  ⟨equivalence registers (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName := ["candidate_vadd_14", "candidate_vto_copy_52", "candidate_vto_copy_4", "candidate_vmul_41", "candidate_vto_copy_18", "candidate_vmul_42", "candidate_vrsqrt_1", "candidate_vmul_43", "candidate_vsum_4", "candidate_vpow_3", "candidate_vmul_44", "candidate_vmul_45", "candidate_vdiv", "candidate_vpow_4", "candidate_vmul_46", "candidate_vmul_47", "candidate_vadd_21", "candidate_vto_copy_53", "candidate_vadd_19", "candidate_vcat_12", "candidate_vto_copy_3", "candidate_vmm_9", "candidate_vcat_11", "candidate_vto_copy_2", "candidate_vmm_10", "candidate_vto_copy_54", "candidate_vto_copy_1", "candidate_vmul_48", "candidate_vto_copy_16", "candidate_vmul_49", "candidate_vrsqrt", "candidate_vmul_50", "candidate_vsum_5", "candidate_vpow_5", "candidate_vmul_51", "candidate_vmul_52", "candidate_vdiv_1", "candidate_vpow_6", "candidate_vmul_53", "candidate_vmul_54", "candidate_vadd_22", "candidate_vto_copy_55", "candidate_vto_copy", "candidate_vmm_11", "candidate_vadd_23", "out"]
private abbrev donor := CandidatePair.donorBody
private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev former := CandidatePair.former
private abbrev slice (xs : List ComputeStmt) (o n : Nat) := (xs.drop o).take n

private theorem capacity (r : RegionName) (used : r ∈ ports) : former r = sourceBounds names limits r := by
  have checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

private theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

private theorem adjacent (xs : List ComputeStmt) (o a b : Nat) :
    slice xs o a ++ slice xs (o+a) b = slice xs o (a+b) := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

private theorem bind0 : ProgramCorrespondence names (slice donor 811 12) (slice body 662 12) := by
  prove_gradient_correspondence

private theorem bounded0 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 811 12) := by
  prove_bound_transfer capacity

private theorem bind12 : ProgramCorrespondence names (slice donor 823 12) (slice body 674 12) := by
  prove_gradient_correspondence

private theorem bounded12 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 823 12) := by
  prove_bound_transfer capacity

private theorem bind24 : ProgramCorrespondence names (slice donor 835 12) (slice body 686 12) := by
  prove_gradient_correspondence

private theorem bounded24 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 835 12) := by
  prove_bound_transfer capacity

private theorem bind36 : ProgramCorrespondence names (slice donor 847 12) (slice body 698 12) := by
  prove_gradient_correspondence

private theorem bounded36 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 847 12) := by
  prove_bound_transfer capacity

private theorem bind48 : ProgramCorrespondence names (slice donor 859 12) (slice body 710 12) := by
  prove_gradient_correspondence

private theorem bounded48 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 859 12) := by
  prove_bound_transfer capacity

private theorem bind60 : ProgramCorrespondence names (slice donor 871 12) (slice body 722 12) := by
  prove_gradient_correspondence

private theorem bounded60 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 871 12) := by
  prove_bound_transfer capacity

private theorem bind72 : ProgramCorrespondence names (slice donor 883 12) (slice body 734 12) := by
  prove_gradient_correspondence

private theorem bounded72 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 883 12) := by
  prove_bound_transfer capacity

private theorem bind84 : ProgramCorrespondence names (slice donor 895 12) (slice body 746 12) := by
  prove_gradient_correspondence

private theorem bounded84 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 895 12) := by
  prove_bound_transfer capacity

private theorem bind96 : ProgramCorrespondence names (slice donor 907 12) (slice body 758 12) := by
  prove_gradient_correspondence

private theorem bounded96 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 907 12) := by
  prove_bound_transfer capacity

private theorem bind108 : ProgramCorrespondence names (slice donor 919 12) (slice body 770 12) := by
  prove_gradient_correspondence

private theorem bounded108 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 919 12) := by
  prove_bound_transfer capacity

private theorem bind120 : ProgramCorrespondence names (slice donor 931 12) (slice body 782 12) := by
  prove_gradient_correspondence

private theorem bounded120 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 931 12) := by
  prove_bound_transfer capacity

private theorem bind132 : ProgramCorrespondence names (slice donor 943 12) (slice body 794 12) := by
  prove_gradient_correspondence

private theorem bounded132 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 943 12) := by
  prove_bound_transfer capacity

private theorem bind144 : ProgramCorrespondence names (slice donor 955 12) (slice body 806 12) := by
  prove_gradient_correspondence

private theorem bounded144 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 955 12) := by
  prove_bound_transfer capacity

private theorem bind156 : ProgramCorrespondence names (slice donor 967 12) (slice body 818 12) := by
  prove_gradient_correspondence

private theorem bounded156 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 967 12) := by
  prove_bound_transfer capacity

private theorem bind168 : ProgramCorrespondence names (slice donor 979 12) (slice body 830 12) := by
  prove_gradient_correspondence

private theorem bounded168 (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 979 12) := by
  prove_bound_transfer capacity

private theorem binding : ProgramCorrespondence names (slice donor 811 180) (slice body 662 180) := by
  have h12 := join (bind0) bind12
  rw [adjacent donor 811 12 12, adjacent body 662 12 12] at h12
  have h24 := join (h12) bind24
  rw [adjacent donor 811 24 12, adjacent body 662 24 12] at h24
  have h36 := join (h24) bind36
  rw [adjacent donor 811 36 12, adjacent body 662 36 12] at h36
  have h48 := join (h36) bind48
  rw [adjacent donor 811 48 12, adjacent body 662 48 12] at h48
  have h60 := join (h48) bind60
  rw [adjacent donor 811 60 12, adjacent body 662 60 12] at h60
  have h72 := join (h60) bind72
  rw [adjacent donor 811 72 12, adjacent body 662 72 12] at h72
  have h84 := join (h72) bind84
  rw [adjacent donor 811 84 12, adjacent body 662 84 12] at h84
  have h96 := join (h84) bind96
  rw [adjacent donor 811 96 12, adjacent body 662 96 12] at h96
  have h108 := join (h96) bind108
  rw [adjacent donor 811 108 12, adjacent body 662 108 12] at h108
  have h120 := join (h108) bind120
  rw [adjacent donor 811 120 12, adjacent body 662 120 12] at h120
  have h132 := join (h120) bind132
  rw [adjacent donor 811 132 12, adjacent body 662 132 12] at h132
  have h144 := join (h132) bind144
  rw [adjacent donor 811 144 12, adjacent body 662 144 12] at h144
  have h156 := join (h144) bind156
  rw [adjacent donor 811 156 12, adjacent body 662 156 12] at h156
  have h168 := join (h156) bind168
  rw [adjacent donor 811 168 12, adjacent body 662 168 12] at h168
  exact h168

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (slice donor 811 180) := by
  have h12 := append (bounded0 M) (bounded12 M)
  rw [adjacent donor 811 12 12] at h12
  have h24 := append (h12) (bounded24 M)
  rw [adjacent donor 811 24 12] at h24
  have h36 := append (h24) (bounded36 M)
  rw [adjacent donor 811 36 12] at h36
  have h48 := append (h36) (bounded48 M)
  rw [adjacent donor 811 48 12] at h48
  have h60 := append (h48) (bounded60 M)
  rw [adjacent donor 811 60 12] at h60
  have h72 := append (h60) (bounded72 M)
  rw [adjacent donor 811 72 12] at h72
  have h84 := append (h72) (bounded84 M)
  rw [adjacent donor 811 84 12] at h84
  have h96 := append (h84) (bounded96 M)
  rw [adjacent donor 811 96 12] at h96
  have h108 := append (h96) (bounded108 M)
  rw [adjacent donor 811 108 12] at h108
  have h120 := append (h108) (bounded120 M)
  rw [adjacent donor 811 120 12] at h120
  have h132 := append (h120) (bounded132 M)
  rw [adjacent donor 811 132 12] at h132
  have h144 := append (h132) (bounded144 M)
  rw [adjacent donor 811 144 12] at h144
  have h156 := append (h144) (bounded156 M)
  rw [adjacent donor 811 156 12] at h156
  have h168 := append (h156) (bounded168 M)
  rw [adjacent donor 811 168 12] at h168
  exact h168

private theorem donorTail : slice donor 811 180 = donor.drop 811 := rfl
private theorem actualTail : slice body 662 180 = body.drop 662 := rfl

theorem execute (M : Algebra Word) (s t : State Word)
    (ran : Trace M former (donor.drop 811) (relabel names.symm s) t) :
    Trace M limits (body.drop 662) s (relabel names t) := by
  rw [← donorTail] at ran
  rw [← actualTail]
  exact binding.transfer_trace M limits s t ran.ran (trace _ former _ _ (bounds M) _ ran.safe)

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferenceTailSource
