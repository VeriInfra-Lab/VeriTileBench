import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_reuse_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_mtp_absorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
def limits (reuse : Bool) := if reuse then local_mla_fa4_te_rope_cp_absorb_reuse_fwd.BufferBounds.bounds else BufferBounds.bounds

abbrev targetReuse := local_mla_fa4_te_rope_cp_absorb_reuse_fwd.Kernels.original.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

def names : Renaming :=
  ⟨Equiv.refl _, (Equiv.swap ("vsub_4" : RegionName) "vsub_9").trans
    (Equiv.swap ("vsub_5" : RegionName) "vsub_10")⟩

private def ports0 : List RegionName := ["input0", "out", "parameter0", "parameter1", "parameter2", "parameter3", "parameter4", "parameter5", "parameter6", "vadd", "vadd_1", "vadd_2", "vadd_3", "vadd_4", "vadd_5", "vadd_6"]

private def ports1 : List RegionName := ["vadd_7", "vbitwise_and", "vbmm", "vbmm_2", "vbmm_3", "vcat", "vcat_1", "vcat_3", "vcat_5", "vcat_6", "vcat_7", "vcat_8", "vcos", "vcumsum_1", "vdiv", "veq"]

private def ports2 : List RegionName := ["vmean", "vmean_1", "vmm", "vmm_1", "vmm_2", "vmm_3", "vmm_4", "vmul", "vmul_1", "vmul_10", "vmul_13", "vmul_14", "vmul_15", "vmul_16", "vmul_17", "vmul_18"]

private def ports3 : List RegionName := ["vmul_19", "vmul_2", "vmul_20", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vmul_25", "vmul_3", "vmul_4", "vmul_5", "vmul_6", "vmul_7", "vmul_9", "vne", "vpow_1"]

private def ports4 : List RegionName := ["vpow_3", "vpow_4", "vreciprocal", "vrsqrt", "vrsqrt_1", "vsin", "vsoftmax", "vsub", "vsub_1", "vsub_4", "vsub_5", "vto_copy", "vto_copy_1", "vto_copy_14", "vto_copy_16", "vto_copy_17"]

private def ports5 : List RegionName := ["vto_copy_18", "vto_copy_2", "vto_copy_20", "vto_copy_21", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_25", "vto_copy_3", "vto_copy_4", "vto_copy_5", "vto_copy_6", "vtril", "vwhere"]

private def ports := ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4 ++ ports5

private def valid (reuse : Bool) (r : RegionName) : Bool :=
  decide (former r = sourceBounds names (limits reuse) r)

private theorem ports0_valid (reuse : Bool) : ports0.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

private theorem ports1_valid (reuse : Bool) : ports1.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

private theorem ports2_valid (reuse : Bool) : ports2.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

private theorem ports3_valid (reuse : Bool) : ports3.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

private theorem ports4_valid (reuse : Bool) : ports4.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

private theorem ports5_valid (reuse : Bool) : ports5.all (valid reuse) = Bool.true := by
  cases reuse <;> decide +kernel

theorem capacity (reuse : Bool) (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names (limits reuse) r := by
  have checked : ports.all (valid reuse) = Bool.true := by
    simp only [ports, List.all_append, ports0_valid, ports1_valid, ports2_valid, ports3_valid, ports4_valid, ports5_valid, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem same_reference : targetReuse = target := rfl

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource
