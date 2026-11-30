import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_mtp_absorb_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_mtp_absorb_wgrad.BufferBounds.bounds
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
  ["input0", "input1", "out", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6", "vadd_7", "vbitwise_and", "vbmm", "vbmm_2", "vbmm_4", "vbmm_5", "vbmm_6", "vcat", "vcat_1", "vcat_3", "vcat_5", "vcat_6", "vcat_7", "vcat_8", "vcat_9", "vcos", "vcumsum_1", "vdiv", "veq", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmm_5", "vmm_6", "vmul", "vmul_1", "vmul_10", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25", "vmul_26", "vmul_3", "vmul_4", "vmul_5", "vmul_6", "vmul_7", "vmul_9", "vne", "vpow_1", "vpow_3", "vpow_4", "vreciprocal", "vrsqrt", "vrsqrt_1", "vsin", "vsoftmax", "vsoftmax_backward_data", "vsub", "vsub_1", "vsub_4", "vsub_5", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_26", "vto_copy_27", "vto_copy_28", "vto_copy_3", "vto_copy_4", "vto_copy_6", "vtril", "vwhere"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_mtp_absorb_reuse_wgrad.ReferenceSource
