import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_dx.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_dx.BufferBounds.bounds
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

private def ports : List RegionName :=
  ["input0", "input1", "out", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vadd_10", "vadd_11", "vadd_12", "vadd_13", "vadd_14", "vadd_15", "vadd_16", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vadd_7", "vadd_8", "vadd_9", "vbitwise_and", "vbmm", "vbmm_2", "vbmm_4", "vbmm_5", "vbmm_6", "vbmm_7", "vcat", "vcat_1", "vcat_10", "vcat_11", "vcat_3", "vcat_5", "vcat_6", "vcat_7", "vcat_8", "vcat_9", "vcos", "vcumsum_1", "vdiv", "vdiv_2", "vdiv_3", "veq", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmm_5", "vmm_6", "vmm_7", "vmm_8", "vmm_9", "vmul", "vmul_1", "vmul_10", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25", "vmul_26", "vmul_27", "vmul_28", "vmul_29", "vmul_3", "vmul_30", "vmul_31", "vmul_32", "vmul_33", "vmul_34", "vmul_35", "vmul_36", "vmul_37", "vmul_38", "vmul_39", "vmul_4", "vmul_40", "vmul_41", "vmul_42", "vmul_43", "vmul_44", "vmul_45", "vmul_46", "vmul_47", "vmul_48", "vmul_5", "vmul_6", "vmul_7", "vmul_9", "vne", "vneg", "vneg_1", "vpow_1", "vpow_3", "vpow_4", "vpow_5", "vpow_6", "vpow_7", "vpow_8", "vreciprocal", "vrsqrt", "vrsqrt_1", "vsin", "vslice_backward", "vslice_backward_1", "vslice_backward_2", "vslice_backward_3", "vsoftmax", "vsoftmax_backward_data", "vsub", "vsub_1", "vsub_4", "vsub_5", "vsum_1", "vsum_2", "vsum_3", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_26", "vto_copy_27", "vto_copy_28", "vto_copy_29", "vto_copy_3", "vto_copy_30", "vto_copy_31", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtril", "vwhere"]

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.ReferenceSource
