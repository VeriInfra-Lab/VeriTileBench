import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidateAdjointSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r184_lane" : RegName), ("r198_lane" : RegName)],
   [("r184_value" : RegName), ("r198_value" : RegName), ("r212_value" : RegName), ("r226_value" : RegName), ("r240_value" : RegName)],
   [("r184_z" : RegName), ("r198_z" : RegName), ("r212_z" : RegName), ("r226_z" : RegName), ("r240_z" : RegName)],
   [("r185_col" : RegName), ("r199_col" : RegName)],
   [("r185_group" : RegName), ("r199_group" : RegName)],
   [("r185_lane" : RegName), ("r199_lane" : RegName)],
   [("r185_left" : RegName), ("r199_left" : RegName)],
   [("r185_right" : RegName), ("r199_right" : RegName)],
   [("r185_row" : RegName), ("r199_row" : RegName)],
   [("r185_value" : RegName), ("r199_value" : RegName), ("r213_value" : RegName), ("r227_value" : RegName), ("r241_value" : RegName)],
   [("r186_col" : RegName), ("r200_col" : RegName)],
   [("r186_group" : RegName), ("r200_group" : RegName)],
   [("r186_lane" : RegName), ("r200_lane" : RegName)],
   [("r186_left" : RegName), ("r200_left" : RegName)],
   [("r186_right" : RegName), ("r200_right" : RegName)],
   [("r186_row" : RegName), ("r200_row" : RegName)],
   [("r186_value" : RegName), ("r200_value" : RegName), ("r214_value" : RegName), ("r228_value" : RegName), ("r242_value" : RegName)],
   [("r187_value" : RegName), ("r201_value" : RegName), ("r215_value" : RegName), ("r229_value" : RegName), ("r243_value" : RegName)],
   [("r187_z" : RegName), ("r201_z" : RegName), ("r215_z" : RegName), ("r229_z" : RegName), ("r243_z" : RegName)],
   [("r188_value" : RegName), ("r202_value" : RegName), ("r216_value" : RegName), ("r230_value" : RegName), ("r244_value" : RegName)],
   [("r188_z" : RegName), ("r202_z" : RegName), ("r216_z" : RegName), ("r230_z" : RegName), ("r244_z" : RegName)],
   [("r189_value" : RegName), ("r203_value" : RegName), ("r217_value" : RegName), ("r231_value" : RegName), ("r245_value" : RegName)],
   [("r189_z" : RegName), ("r203_z" : RegName), ("r217_z" : RegName), ("r231_z" : RegName), ("r245_z" : RegName)],
   [("r190_value" : RegName), ("r204_value" : RegName), ("r218_value" : RegName), ("r232_value" : RegName), ("r246_value" : RegName)],
   [("r190_z" : RegName), ("r204_z" : RegName), ("r218_z" : RegName)],
   [("r191_value" : RegName), ("r205_value" : RegName), ("r219_value" : RegName), ("r233_value" : RegName), ("r247_value" : RegName)],
   [("r191_z" : RegName), ("r205_z" : RegName), ("r219_z" : RegName)],
   [("r192_value" : RegName), ("r206_value" : RegName), ("r220_value" : RegName), ("r234_value" : RegName), ("r248_value" : RegName)],
   [("r192_z" : RegName), ("r206_z" : RegName), ("r220_z" : RegName), ("r234_z" : RegName)],
   [("r193_value" : RegName), ("r207_value" : RegName), ("r221_value" : RegName), ("r235_value" : RegName), ("r249_value" : RegName)],
   [("r193_z" : RegName), ("r207_z" : RegName), ("r221_z" : RegName), ("r235_z" : RegName), ("r249_z" : RegName)],
   [("r194_value" : RegName), ("r208_value" : RegName), ("r222_value" : RegName), ("r236_value" : RegName)],
   [("r194_z" : RegName), ("r208_z" : RegName), ("r222_z" : RegName), ("r236_z" : RegName)],
   [("r195_value" : RegName), ("r209_value" : RegName), ("r223_value" : RegName), ("r237_value" : RegName)],
   [("r195_z" : RegName), ("r209_z" : RegName), ("r223_z" : RegName), ("r237_z" : RegName)],
   [("r196_value" : RegName), ("r210_value" : RegName), ("r224_value" : RegName), ("r238_value" : RegName)],
   [("r196_z" : RegName), ("r210_z" : RegName), ("r224_z" : RegName), ("r238_z" : RegName)],
   [("r197_value" : RegName), ("r211_value" : RegName), ("r225_value" : RegName), ("r239_value" : RegName)],
   [("r197_z" : RegName), ("r211_z" : RegName), ("r225_z" : RegName), ("r239_z" : RegName)],
   [("r199_z" : RegName), ("r213_z" : RegName), ("r227_z" : RegName), ("r241_z" : RegName)],
   [("r200_z" : RegName), ("r214_z" : RegName), ("r228_z" : RegName), ("r242_z" : RegName)],
   [("r207_lane" : RegName), ("r221_lane" : RegName)],
   [("r218_col" : RegName), ("r232_col" : RegName)],
   [("r218_lane" : RegName), ("r232_lane" : RegName)],
   [("r218_left" : RegName), ("r232_left" : RegName)],
   [("r218_right" : RegName), ("r232_right" : RegName)],
   [("r218_row" : RegName), ("r232_row" : RegName)],
   [("r219_col" : RegName), ("r233_col" : RegName)],
   [("r219_lane" : RegName), ("r233_lane" : RegName)],
   [("r219_left" : RegName), ("r233_left" : RegName)],
   [("r219_right" : RegName), ("r233_right" : RegName)],
   [("r219_row" : RegName), ("r233_row" : RegName)],
   [("r224_lane" : RegName), ("r238_lane" : RegName)],
   [("r232_z" : RegName), ("r246_z" : RegName)],
   [("r233_z" : RegName), ("r247_z" : RegName)],
   [("r234_col" : RegName), ("r248_col" : RegName)],
   [("r234_lane" : RegName), ("r248_lane" : RegName)],
   [("r234_left" : RegName), ("r248_left" : RegName)],
   [("r234_right" : RegName), ("r248_right" : RegName)],
   [("r234_row" : RegName), ("r248_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_16" : RegionName), ("candidate_vadd_25" : RegionName), ("candidate_vadd_22" : RegionName), ("candidate_vadd_19" : RegionName)],
   [("candidate_vadd_17" : RegionName), ("candidate_vadd_26" : RegionName), ("candidate_vadd_23" : RegionName), ("candidate_vadd_20" : RegionName)],
   [("candidate_vadd_18" : RegionName), ("candidate_vadd_24" : RegionName), ("candidate_vadd_21" : RegionName)],
   [("candidate_vbmm_24" : RegionName), ("candidate_vbmm_30" : RegionName)],
   [("candidate_vbmm_25" : RegionName), ("candidate_vbmm_31" : RegionName)],
   [("candidate_vcat_11" : RegionName), ("candidate_vcat_14" : RegionName), ("candidate_vcat_13" : RegionName), ("candidate_vcat_12" : RegionName)],
   [("candidate_vcat_15" : RegionName), ("candidate_vcat_17" : RegionName), ("candidate_vcat_16" : RegionName)],
   [("candidate_vmul_41" : RegionName), ("candidate_vmul_59" : RegionName), ("candidate_vmul_56" : RegionName), ("candidate_vmul_53" : RegionName), ("candidate_vmul_50" : RegionName), ("candidate_vmul_47" : RegionName), ("candidate_vmul_44" : RegionName)],
   [("candidate_vmul_42" : RegionName), ("candidate_vmul_60" : RegionName), ("candidate_vmul_57" : RegionName), ("candidate_vmul_54" : RegionName), ("candidate_vmul_51" : RegionName), ("candidate_vmul_48" : RegionName), ("candidate_vmul_45" : RegionName)],
   [("candidate_vmul_43" : RegionName), ("candidate_vmul_61" : RegionName), ("candidate_vmul_58" : RegionName), ("candidate_vmul_55" : RegionName), ("candidate_vmul_52" : RegionName), ("candidate_vmul_49" : RegionName), ("candidate_vmul_46" : RegionName)],
   [("candidate_vto_copy_67" : RegionName), ("candidate_vto_copy_76" : RegionName)],
   [("candidate_vto_copy_68" : RegionName), ("candidate_vto_copy_77" : RegionName)],
   [("candidate_vto_copy_69" : RegionName), ("candidate_vto_copy_78" : RegionName)],
   [("candidate_vto_copy_70" : RegionName), ("candidate_vto_copy_79" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_21", "candidate_vadd_22", "candidate_vadd_23", "candidate_vadd_24", "candidate_vadd_25", "candidate_vadd_26", "candidate_vbmm_30", "candidate_vbmm_31", "candidate_vcat_12", "candidate_vcat_13", "candidate_vcat_14", "candidate_vcat_16"]

private def ports1 : List RegionName :=
  ["candidate_vcat_17", "candidate_vdiv_3", "candidate_vdiv_4", "candidate_vmm_11", "candidate_vmm_12", "candidate_vmm_13", "candidate_vmul_44", "candidate_vmul_45", "candidate_vmul_46", "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49", "candidate_vmul_50", "candidate_vmul_51"]

private def ports2 : List RegionName :=
  ["candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54", "candidate_vmul_55", "candidate_vmul_56", "candidate_vmul_57", "candidate_vmul_58", "candidate_vmul_59", "candidate_vmul_60", "candidate_vmul_61", "candidate_vneg_2", "candidate_vneg_3", "candidate_vpow_6", "candidate_vpow_7"]

private def ports3 : List RegionName :=
  ["candidate_vpow_8", "candidate_vpow_9", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vselect_backward", "candidate_vselect_backward_1", "candidate_vselect_backward_2", "candidate_vselect_backward_3", "candidate_vsum_4", "candidate_vsum_5", "candidate_vsum_6", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2"]

private def ports4 : List RegionName :=
  ["candidate_vto_copy_20", "candidate_vto_copy_22", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "candidate_vto_copy_76", "candidate_vto_copy_77", "candidate_vto_copy_78", "candidate_vto_copy_79", "out"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_dx.CandidateAdjointSource
