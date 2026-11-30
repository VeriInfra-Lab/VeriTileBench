import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateTailSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  []

private def regions : List (RegionName × RegionName) :=
  []

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_13", "candidate_vadd_14", "candidate_vadd_15", "candidate_vadd_16", "candidate_vadd_17", "candidate_vadd_18", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_13", "candidate_vbmm_14", "candidate_vbmm_15", "candidate_vbmm_16", "candidate_vbmm_18", "candidate_vbmm_19", "candidate_vbmm_20"]

private def ports1 : List RegionName :=
  ["candidate_vbmm_21", "candidate_vbmm_23", "candidate_vbmm_24", "candidate_vbmm_25", "candidate_vbmm_26", "candidate_vbmm_28", "candidate_vbmm_29", "candidate_vbmm_32", "candidate_vbmm_33", "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_10", "candidate_vcat_11", "candidate_vcat_13", "candidate_vcat_14", "candidate_vcat_15"]

private def ports2 : List RegionName :=
  ["candidate_vcat_8", "candidate_vcat_9", "candidate_vexp", "candidate_vexp_1", "candidate_vexp_2", "candidate_vgt_3", "candidate_vgt_4", "candidate_vgt_5", "candidate_vgt_6", "candidate_vgt_7", "candidate_vgt_8", "candidate_vlogsumexp_3", "candidate_vlogsumexp_4", "candidate_vlogsumexp_5", "candidate_vmasked_fill_3", "candidate_vmasked_fill_4"]

private def ports3 : List RegionName :=
  ["candidate_vmasked_fill_5", "candidate_vmasked_fill_6", "candidate_vmasked_fill_7", "candidate_vmasked_fill_8", "candidate_vmm_10", "candidate_vmul_26", "candidate_vmul_27", "candidate_vmul_28", "candidate_vmul_29", "candidate_vmul_30", "candidate_vmul_31", "candidate_vmul_33", "candidate_vmul_34", "candidate_vmul_35", "candidate_vmul_36", "candidate_vmul_38"]

private def ports4 : List RegionName :=
  ["candidate_vmul_39", "candidate_vmul_40", "candidate_vmul_41", "candidate_vmul_43", "candidate_vsoftmax_3", "candidate_vsoftmax_4", "candidate_vsoftmax_5", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_12", "candidate_vsub_13", "candidate_vsub_14", "candidate_vsub_15", "candidate_vsub_16", "candidate_vsub_17", "candidate_vsub_18"]

private def ports5 : List RegionName :=
  ["candidate_vsub_7", "candidate_vsub_8", "candidate_vsub_9", "candidate_vsum_1", "candidate_vsum_2", "candidate_vsum_3", "candidate_vto_copy_24", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_46", "candidate_vto_copy_47", "candidate_vto_copy_48", "candidate_vto_copy_49", "candidate_vto_copy_50", "candidate_vto_copy_51", "candidate_vto_copy_52"]

private def ports6 : List RegionName :=
  ["candidate_vto_copy_53", "candidate_vto_copy_54", "candidate_vto_copy_55", "candidate_vto_copy_56", "candidate_vto_copy_57", "candidate_vto_copy_59", "candidate_vto_copy_60", "candidate_vto_copy_61", "candidate_vto_copy_62", "candidate_vto_copy_63", "candidate_vto_copy_64", "candidate_vto_copy_65", "candidate_vto_copy_67", "candidate_vto_copy_68", "candidate_vto_copy_69", "candidate_vto_copy_70"]

private def ports7 : List RegionName :=
  ["candidate_vto_copy_71", "candidate_vto_copy_72", "candidate_vto_copy_73", "candidate_vto_copy_75", "candidate_vto_copy_76", "out"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5 ++ ports6 ++ ports7

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

private theorem cap5 : ports5.all sameCapacity = Bool.true := by decide +kernel

private theorem cap6 : ports6.all sameCapacity = Bool.true := by decide +kernel

private theorem cap7 : ports7.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, cap5, cap6, cap7, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_wgrad.CandidateTailSource
