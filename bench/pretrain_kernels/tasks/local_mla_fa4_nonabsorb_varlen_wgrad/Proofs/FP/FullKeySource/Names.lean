import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullKeySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r55_value" : RegName), ("r68_value" : RegName)),
   (("r55_z" : RegName), ("r68_z" : RegName)),
   (("r56_value" : RegName), ("r69_value" : RegName)),
   (("r56_z" : RegName), ("r69_z" : RegName)),
   (("r57_value" : RegName), ("r70_value" : RegName)),
   (("r57_z" : RegName), ("r70_z" : RegName)),
   (("r58_value" : RegName), ("r71_value" : RegName)),
   (("r58_z" : RegName), ("r71_z" : RegName)),
   (("r59_value" : RegName), ("r72_value" : RegName)),
   (("r59_z" : RegName), ("r72_z" : RegName)),
   (("r60_value" : RegName), ("r73_value" : RegName)),
   (("r60_z" : RegName), ("r73_z" : RegName)),
   (("r61_value" : RegName), ("r74_value" : RegName)),
   (("r61_z" : RegName), ("r74_z" : RegName)),
   (("r68_value" : RegName), ("r55_value" : RegName)),
   (("r68_z" : RegName), ("r55_z" : RegName)),
   (("r69_value" : RegName), ("r56_value" : RegName)),
   (("r69_z" : RegName), ("r56_z" : RegName)),
   (("r70_value" : RegName), ("r57_value" : RegName)),
   (("r70_z" : RegName), ("r57_z" : RegName)),
   (("r71_value" : RegName), ("r58_value" : RegName)),
   (("r71_z" : RegName), ("r58_z" : RegName)),
   (("r72_value" : RegName), ("r59_value" : RegName)),
   (("r72_z" : RegName), ("r59_z" : RegName)),
   (("r73_value" : RegName), ("r60_value" : RegName)),
   (("r73_z" : RegName), ("r60_z" : RegName)),
   (("r74_value" : RegName), ("r61_value" : RegName)),
   (("r74_z" : RegName), ("r61_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_5" : RegionName), ("vadd_6" : RegionName)),
   (("candidate_vcat_5" : RegionName), ("vcat_6" : RegionName)),
   (("candidate_vmm_2" : RegionName), ("vmm_2" : RegionName)),
   (("candidate_vmul_17" : RegionName), ("vmul_21" : RegionName)),
   (("candidate_vmul_18" : RegionName), ("vmul_22" : RegionName)),
   (("candidate_vmul_19" : RegionName), ("vmul_23" : RegionName)),
   (("candidate_vmul_20" : RegionName), ("vmul_24" : RegionName)),
   (("candidate_vsub_5" : RegionName), ("vsub_5" : RegionName)),
   (("candidate_vto_copy_14" : RegionName), ("vto_copy_17" : RegionName)),
   (("candidate_vto_copy_15" : RegionName), ("vto_copy_18" : RegionName)),
   (("vadd_6" : RegionName), ("candidate_vadd_5" : RegionName)),
   (("vcat_6" : RegionName), ("candidate_vcat_5" : RegionName)),
   (("vmm_2" : RegionName), ("candidate_vmm_2" : RegionName)),
   (("vmul_21" : RegionName), ("candidate_vmul_17" : RegionName)),
   (("vmul_22" : RegionName), ("candidate_vmul_18" : RegionName)),
   (("vmul_23" : RegionName), ("candidate_vmul_19" : RegionName)),
   (("vmul_24" : RegionName), ("candidate_vmul_20" : RegionName)),
   (("vsub_5" : RegionName), ("candidate_vsub_5" : RegionName)),
   (("vto_copy_17" : RegionName), ("candidate_vto_copy_14" : RegionName)),
   (("vto_copy_18" : RegionName), ("candidate_vto_copy_15" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vadd_6", "vcat_6", "vmm_2", "vmul_21", "vmul_22", "vmul_23", "vmul_24", "vsub_5", "vto_copy_17", "vto_copy_18"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullKeySource
