import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceOutputSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_wgrad.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r80_col" : RegName), ("r83_col" : RegName)),
   (("r80_lane" : RegName), ("r83_lane" : RegName)),
   (("r80_left" : RegName), ("r83_left" : RegName)),
   (("r80_right" : RegName), ("r83_right" : RegName)),
   (("r80_row" : RegName), ("r83_row" : RegName)),
   (("r80_value" : RegName), ("r83_value" : RegName)),
   (("r81_col" : RegName), ("r84_col" : RegName)),
   (("r81_group" : RegName), ("r84_group" : RegName)),
   (("r81_lane" : RegName), ("r84_lane" : RegName)),
   (("r81_left" : RegName), ("r84_left" : RegName)),
   (("r81_right" : RegName), ("r84_right" : RegName)),
   (("r81_row" : RegName), ("r84_row" : RegName)),
   (("r81_value" : RegName), ("r84_value" : RegName)),
   (("r82_col" : RegName), ("r85_col" : RegName)),
   (("r82_group" : RegName), ("r85_group" : RegName)),
   (("r82_lane" : RegName), ("r85_lane" : RegName)),
   (("r82_left" : RegName), ("r85_left" : RegName)),
   (("r82_right" : RegName), ("r85_right" : RegName)),
   (("r82_row" : RegName), ("r85_row" : RegName)),
   (("r82_value" : RegName), ("r85_value" : RegName)),
   (("r83_col" : RegName), ("r80_col" : RegName)),
   (("r83_lane" : RegName), ("r80_lane" : RegName)),
   (("r83_left" : RegName), ("r80_left" : RegName)),
   (("r83_right" : RegName), ("r80_right" : RegName)),
   (("r83_row" : RegName), ("r80_row" : RegName)),
   (("r83_value" : RegName), ("r86_value" : RegName)),
   (("r83_z" : RegName), ("r86_z" : RegName)),
   (("r84_col" : RegName), ("r81_col" : RegName)),
   (("r84_dot_grad" : RegName), ("r87_dot_grad" : RegName)),
   (("r84_group" : RegName), ("r81_group" : RegName)),
   (("r84_lane" : RegName), ("r87_lane" : RegName)),
   (("r84_left" : RegName), ("r81_left" : RegName)),
   (("r84_right" : RegName), ("r81_right" : RegName)),
   (("r84_row" : RegName), ("r81_row" : RegName)),
   (("r84_row_grad" : RegName), ("r87_row_grad" : RegName)),
   (("r84_row_values" : RegName), ("r87_row_values" : RegName)),
   (("r84_value" : RegName), ("r87_value" : RegName)),
   (("r84_weighted" : RegName), ("r87_weighted" : RegName)),
   (("r84_z" : RegName), ("r87_z" : RegName)),
   (("r85_col" : RegName), ("r82_col" : RegName)),
   (("r85_group" : RegName), ("r82_group" : RegName)),
   (("r85_lane" : RegName), ("r82_lane" : RegName)),
   (("r85_left" : RegName), ("r82_left" : RegName)),
   (("r85_right" : RegName), ("r82_right" : RegName)),
   (("r85_row" : RegName), ("r82_row" : RegName)),
   (("r85_value" : RegName), ("r88_value" : RegName)),
   (("r85_z" : RegName), ("r88_z" : RegName)),
   (("r86_value" : RegName), ("r89_value" : RegName)),
   (("r86_z" : RegName), ("r89_z" : RegName)),
   (("r87_col" : RegName), ("r90_col" : RegName)),
   (("r87_dot_grad" : RegName), ("r84_dot_grad" : RegName)),
   (("r87_group" : RegName), ("r90_group" : RegName)),
   (("r87_lane" : RegName), ("r90_lane" : RegName)),
   (("r87_left" : RegName), ("r90_left" : RegName)),
   (("r87_right" : RegName), ("r90_right" : RegName)),
   (("r87_row" : RegName), ("r90_row" : RegName)),
   (("r87_row_grad" : RegName), ("r84_row_grad" : RegName)),
   (("r87_row_values" : RegName), ("r84_row_values" : RegName)),
   (("r87_value" : RegName), ("r90_value" : RegName)),
   (("r87_weighted" : RegName), ("r84_weighted" : RegName)),
   (("r87_z" : RegName), ("r84_z" : RegName)),
   (("r88_value" : RegName), ("r91_value" : RegName)),
   (("r88_z" : RegName), ("r91_z" : RegName)),
   (("r89_col" : RegName), ("r92_col" : RegName)),
   (("r89_lane" : RegName), ("r92_lane" : RegName)),
   (("r89_left" : RegName), ("r92_left" : RegName)),
   (("r89_right" : RegName), ("r92_right" : RegName)),
   (("r89_row" : RegName), ("r92_row" : RegName)),
   (("r89_value" : RegName), ("r92_value" : RegName)),
   (("r89_z" : RegName), ("r83_z" : RegName)),
   (("r90_col" : RegName), ("r87_col" : RegName)),
   (("r90_group" : RegName), ("r87_group" : RegName)),
   (("r90_lane" : RegName), ("r81_lane" : RegName)),
   (("r90_left" : RegName), ("r87_left" : RegName)),
   (("r90_right" : RegName), ("r87_right" : RegName)),
   (("r90_row" : RegName), ("r87_row" : RegName)),
   (("r90_value" : RegName), ("r81_value" : RegName)),
   (("r91_value" : RegName), ("r82_value" : RegName)),
   (("r91_z" : RegName), ("r85_z" : RegName)),
   (("r92_col" : RegName), ("r89_col" : RegName)),
   (("r92_lane" : RegName), ("r89_lane" : RegName)),
   (("r92_left" : RegName), ("r89_left" : RegName)),
   (("r92_right" : RegName), ("r89_right" : RegName)),
   (("r92_row" : RegName), ("r89_row" : RegName)),
   (("r92_value" : RegName), ("r80_value" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("vbmm_2" : RegionName), ("vbmm_4" : RegionName)),
   (("vbmm_3" : RegionName), ("vbmm_5" : RegionName)),
   (("vbmm_4" : RegionName), ("vbmm_6" : RegionName)),
   (("vbmm_5" : RegionName), ("vbmm_3" : RegionName)),
   (("vbmm_6" : RegionName), ("vbmm_2" : RegionName)),
   (("vcat_6" : RegionName), ("vcat_7" : RegionName)),
   (("vcat_7" : RegionName), ("vcat_6" : RegionName)),
   (("vcat_8" : RegionName), ("vcat_9" : RegionName)),
   (("vcat_9" : RegionName), ("vcat_8" : RegionName)),
   (("vmul_22" : RegionName), ("vmul_26" : RegionName)),
   (("vmul_26" : RegionName), ("vmul_22" : RegionName)),
   (("vto_copy_22" : RegionName), ("vto_copy_24" : RegionName)),
   (("vto_copy_24" : RegionName), ("vto_copy_26" : RegionName)),
   (("vto_copy_25" : RegionName), ("vto_copy_27" : RegionName)),
   (("vto_copy_26" : RegionName), ("vto_copy_28" : RegionName)),
   (("vto_copy_27" : RegionName), ("vto_copy_25" : RegionName)),
   (("vto_copy_28" : RegionName), ("vto_copy_22" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["input1", "out", "vbmm_2", "vbmm_3", "vbmm_4", "vcat_6", "vcat_8", "vmm_3", "vmm_5", "vmm_6", "vmul_22", "vsoftmax", "vsoftmax_backward_data", "vto_copy_22", "vto_copy_24", "vto_copy_25", "vto_copy_26", "vto_copy_6"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.ReferenceOutputSource
