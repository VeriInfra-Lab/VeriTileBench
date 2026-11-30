import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateOutputSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r160_value" : RegName), ("r200_value" : RegName), ("r192_value" : RegName), ("r184_value" : RegName), ("r176_value" : RegName), ("r168_value" : RegName)],
   [("r160_z" : RegName), ("r176_z" : RegName), ("r168_z" : RegName)],
   [("r161_value" : RegName), ("r193_value" : RegName), ("r185_value" : RegName), ("r177_value" : RegName), ("r169_value" : RegName)],
   [("r161_z" : RegName), ("r193_z" : RegName), ("r185_z" : RegName), ("r177_z" : RegName), ("r169_z" : RegName)],
   [("r162_value" : RegName), ("r194_value" : RegName), ("r186_value" : RegName), ("r178_value" : RegName), ("r170_value" : RegName)],
   [("r162_z" : RegName), ("r194_z" : RegName), ("r186_z" : RegName), ("r178_z" : RegName), ("r170_z" : RegName)],
   [("r163_value" : RegName), ("r195_value" : RegName), ("r187_value" : RegName), ("r179_value" : RegName), ("r171_value" : RegName)],
   [("r163_z" : RegName), ("r195_z" : RegName), ("r187_z" : RegName), ("r179_z" : RegName), ("r171_z" : RegName)],
   [("r164_lane" : RegName), ("r172_lane" : RegName)],
   [("r164_value" : RegName), ("r196_value" : RegName), ("r188_value" : RegName), ("r180_value" : RegName), ("r172_value" : RegName)],
   [("r164_z" : RegName), ("r196_z" : RegName), ("r188_z" : RegName), ("r180_z" : RegName), ("r172_z" : RegName)],
   [("r165_value" : RegName), ("r197_value" : RegName), ("r189_value" : RegName), ("r181_value" : RegName), ("r173_value" : RegName)],
   [("r165_z" : RegName), ("r197_z" : RegName), ("r189_z" : RegName), ("r181_z" : RegName), ("r173_z" : RegName)],
   [("r166_value" : RegName), ("r198_value" : RegName), ("r190_value" : RegName), ("r182_value" : RegName), ("r174_value" : RegName)],
   [("r166_z" : RegName), ("r198_z" : RegName), ("r190_z" : RegName), ("r182_z" : RegName), ("r174_z" : RegName)],
   [("r167_value" : RegName), ("r199_value" : RegName), ("r191_value" : RegName), ("r183_value" : RegName), ("r175_value" : RegName)],
   [("r167_z" : RegName), ("r175_z" : RegName)],
   [("r175_col" : RegName), ("r183_col" : RegName)],
   [("r175_lane" : RegName), ("r183_lane" : RegName)],
   [("r175_left" : RegName), ("r183_left" : RegName)],
   [("r175_right" : RegName), ("r183_right" : RegName)],
   [("r175_row" : RegName), ("r183_row" : RegName)],
   [("r176_col" : RegName), ("r184_col" : RegName)],
   [("r176_lane" : RegName), ("r184_lane" : RegName)],
   [("r176_left" : RegName), ("r184_left" : RegName)],
   [("r176_right" : RegName), ("r184_right" : RegName)],
   [("r176_row" : RegName), ("r184_row" : RegName)],
   [("r181_lane" : RegName), ("r189_lane" : RegName)],
   [("r183_z" : RegName), ("r191_z" : RegName)],
   [("r184_z" : RegName), ("r200_z" : RegName), ("r192_z" : RegName)],
   [("r191_col" : RegName), ("r199_col" : RegName)],
   [("r191_lane" : RegName), ("r199_lane" : RegName)],
   [("r191_left" : RegName), ("r199_left" : RegName)],
   [("r191_right" : RegName), ("r199_right" : RegName)],
   [("r191_row" : RegName), ("r199_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_18" : RegionName), ("candidate_vadd_20" : RegionName)],
   [("candidate_vadd_21" : RegionName), ("candidate_vadd_24" : RegionName), ("candidate_vadd_23" : RegionName), ("candidate_vadd_22" : RegionName)],
   [("candidate_vcat_10" : RegionName), ("candidate_vcat_11" : RegionName), ("candidate_vcat_9" : RegionName)],
   [("candidate_vdiv_1" : RegionName), ("candidate_vdiv_3" : RegionName)],
   [("candidate_vdiv_2" : RegionName), ("candidate_vdiv_4" : RegionName)],
   [("candidate_vmul_33" : RegionName), ("candidate_vmul_47" : RegionName), ("candidate_vmul_45" : RegionName), ("candidate_vmul_43" : RegionName), ("candidate_vmul_41" : RegionName), ("candidate_vmul_39" : RegionName), ("candidate_vmul_37" : RegionName), ("candidate_vmul_35" : RegionName)],
   [("candidate_vmul_34" : RegionName), ("candidate_vmul_48" : RegionName), ("candidate_vmul_46" : RegionName), ("candidate_vmul_44" : RegionName), ("candidate_vmul_42" : RegionName), ("candidate_vmul_40" : RegionName), ("candidate_vmul_38" : RegionName), ("candidate_vmul_36" : RegionName)],
   [("candidate_vpow_4" : RegionName), ("candidate_vpow_6" : RegionName), ("candidate_vpow_8" : RegionName)],
   [("candidate_vpow_5" : RegionName), ("candidate_vpow_7" : RegionName), ("candidate_vpow_9" : RegionName)],
   [("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_22" : RegionName)],
   [("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_46" : RegionName)],
   [("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_47" : RegionName)],
   [("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_48" : RegionName)],
   [("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_49" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_20", "candidate_vadd_22", "candidate_vadd_23", "candidate_vadd_24", "candidate_vcat_10", "candidate_vcat_9", "candidate_vdiv_1", "candidate_vdiv_2", "candidate_vmm_5", "candidate_vmm_6", "candidate_vmm_7", "candidate_vmul_35"]

private def ports1 : List RegionName :=
  ["candidate_vmul_36", "candidate_vmul_37", "candidate_vmul_38", "candidate_vmul_39", "candidate_vmul_40", "candidate_vmul_41", "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46", "candidate_vmul_47"]

private def ports2 : List RegionName :=
  ["candidate_vmul_48", "candidate_vpow_4", "candidate_vpow_5", "candidate_vpow_6", "candidate_vpow_7", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vselect_backward", "candidate_vsum_2", "candidate_vsum_3", "candidate_vto_copy", "candidate_vto_copy_1"]

private def ports3 : List RegionName :=
  ["candidate_vto_copy_18", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "out"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_nonabsorb_dx.CandidateOutputSource
