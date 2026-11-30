import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ReferenceSource.Names
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.SourceLayout

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice names)

noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 17000000

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.SourceLayout.referenceBody Bool.true
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds

private def ports0 : List RegionName := ["input0", "out", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vadd_2", "vadd_3", "vadd_4"]

private theorem capacity0 : ports0.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports1 : List RegionName := ["vadd_5", "vadd_6", "vadd_7", "vbitwise_and", "vbmm", "vbmm_2", "vbmm_3", "vcat", "vcat_1", "vcat_3", "vcat_5", "vcat_6", "vcat_7", "vcat_8"]

private theorem capacity1 : ports1.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports2 : List RegionName := ["vcos", "vcumsum_1", "vdiv", "veq", "vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmm_4", "vmul", "vmul_1", "vmul_10"]

private theorem capacity2 : ports2.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports3 : List RegionName := ["vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18", "vmul_19", "vmul_2", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25"]

private theorem capacity3 : ports3.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports4 : List RegionName := ["vmul_3", "vmul_4", "vmul_5", "vmul_6", "vmul_7", "vmul_9", "vne", "vpow_1", "vpow_3", "vpow_4", "vreciprocal", "vrsqrt", "vrsqrt_1", "vsin"]

private theorem capacity4 : ports4.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports5 : List RegionName := ["vsoftmax", "vsub", "vsub_1", "vsub_4", "vsub_5", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_16", "vto_copy_17", "vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_21"]

private theorem capacity5 : ports5.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel
private def ports6 : List RegionName := ["vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtril", "vwhere"]

private theorem capacity6 : ports6.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

def ports : List RegionName := ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5 ++ ports6

theorem capacity (r : RegionName) (member : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have all : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    simp only [ports, List.all_append, capacity0, capacity1, capacity2, capacity3, capacity4, capacity5, capacity6, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp all r member)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons step rest ih => exact .cons step ih

#axiomsClean capacity
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.ReferenceSource
