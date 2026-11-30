import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateWriteSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r203_value" : RegName), ("r243_value" : RegName), ("r235_value" : RegName), ("r227_value" : RegName), ("r219_value" : RegName), ("r211_value" : RegName)],
   [("r203_z" : RegName), ("r219_z" : RegName), ("r211_z" : RegName)],
   [("r204_value" : RegName), ("r236_value" : RegName), ("r228_value" : RegName), ("r220_value" : RegName), ("r212_value" : RegName)],
   [("r204_z" : RegName), ("r236_z" : RegName), ("r228_z" : RegName), ("r220_z" : RegName), ("r212_z" : RegName)],
   [("r205_value" : RegName), ("r237_value" : RegName), ("r229_value" : RegName), ("r221_value" : RegName), ("r213_value" : RegName)],
   [("r205_z" : RegName), ("r237_z" : RegName), ("r229_z" : RegName), ("r221_z" : RegName), ("r213_z" : RegName)],
   [("r206_value" : RegName), ("r238_value" : RegName), ("r230_value" : RegName), ("r222_value" : RegName), ("r214_value" : RegName)],
   [("r206_z" : RegName), ("r238_z" : RegName), ("r230_z" : RegName), ("r222_z" : RegName), ("r214_z" : RegName)],
   [("r207_lane" : RegName), ("r215_lane" : RegName)],
   [("r207_value" : RegName), ("r239_value" : RegName), ("r231_value" : RegName), ("r223_value" : RegName), ("r215_value" : RegName)],
   [("r207_z" : RegName), ("r239_z" : RegName), ("r231_z" : RegName), ("r223_z" : RegName), ("r215_z" : RegName)],
   [("r208_value" : RegName), ("r240_value" : RegName), ("r232_value" : RegName), ("r224_value" : RegName), ("r216_value" : RegName)],
   [("r208_z" : RegName), ("r240_z" : RegName), ("r232_z" : RegName), ("r224_z" : RegName), ("r216_z" : RegName)],
   [("r209_value" : RegName), ("r241_value" : RegName), ("r233_value" : RegName), ("r225_value" : RegName), ("r217_value" : RegName)],
   [("r209_z" : RegName), ("r241_z" : RegName), ("r233_z" : RegName), ("r225_z" : RegName), ("r217_z" : RegName)],
   [("r210_value" : RegName), ("r242_value" : RegName), ("r234_value" : RegName), ("r226_value" : RegName), ("r218_value" : RegName)],
   [("r210_z" : RegName), ("r218_z" : RegName)],
   [("r218_col" : RegName), ("r226_col" : RegName)],
   [("r218_lane" : RegName), ("r226_lane" : RegName)],
   [("r218_left" : RegName), ("r226_left" : RegName)],
   [("r218_right" : RegName), ("r226_right" : RegName)],
   [("r218_row" : RegName), ("r226_row" : RegName)],
   [("r219_col" : RegName), ("r227_col" : RegName)],
   [("r219_lane" : RegName), ("r227_lane" : RegName)],
   [("r219_left" : RegName), ("r227_left" : RegName)],
   [("r219_right" : RegName), ("r227_right" : RegName)],
   [("r219_row" : RegName), ("r227_row" : RegName)],
   [("r224_lane" : RegName), ("r232_lane" : RegName)],
   [("r226_z" : RegName), ("r234_z" : RegName)],
   [("r227_z" : RegName), ("r243_z" : RegName), ("r235_z" : RegName)],
   [("r234_col" : RegName), ("r242_col" : RegName)],
   [("r234_lane" : RegName), ("r242_lane" : RegName)],
   [("r234_left" : RegName), ("r242_left" : RegName)],
   [("r234_right" : RegName), ("r242_right" : RegName)],
   [("r234_row" : RegName), ("r242_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_18" : RegionName), ("candidate_vadd_19" : RegionName)],
   [("candidate_vadd_21" : RegionName), ("candidate_vadd_23" : RegionName)],
   [("candidate_vadd_24" : RegionName), ("candidate_vadd_27" : RegionName), ("candidate_vadd_26" : RegionName), ("candidate_vadd_25" : RegionName)],
   [("candidate_vcat_15" : RegionName), ("candidate_vcat_16" : RegionName), ("candidate_vcat_17" : RegionName)],
   [("candidate_vdiv_1" : RegionName), ("candidate_vdiv_3" : RegionName)],
   [("candidate_vdiv_2" : RegionName), ("candidate_vdiv_4" : RegionName)],
   [("candidate_vmul_48" : RegionName), ("candidate_vmul_62" : RegionName), ("candidate_vmul_60" : RegionName), ("candidate_vmul_58" : RegionName), ("candidate_vmul_56" : RegionName), ("candidate_vmul_54" : RegionName), ("candidate_vmul_52" : RegionName), ("candidate_vmul_50" : RegionName)],
   [("candidate_vmul_49" : RegionName), ("candidate_vmul_63" : RegionName), ("candidate_vmul_61" : RegionName), ("candidate_vmul_59" : RegionName), ("candidate_vmul_57" : RegionName), ("candidate_vmul_55" : RegionName), ("candidate_vmul_53" : RegionName), ("candidate_vmul_51" : RegionName)],
   [("candidate_vpow_4" : RegionName), ("candidate_vpow_6" : RegionName), ("candidate_vpow_8" : RegionName)],
   [("candidate_vpow_5" : RegionName), ("candidate_vpow_7" : RegionName), ("candidate_vpow_9" : RegionName)],
   [("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_22" : RegionName)],
   [("candidate_vto_copy_70" : RegionName), ("candidate_vto_copy_76" : RegionName)],
   [("candidate_vto_copy_71" : RegionName), ("candidate_vto_copy_77" : RegionName)],
   [("candidate_vto_copy_72" : RegionName), ("candidate_vto_copy_78" : RegionName)],
   [("candidate_vto_copy_73" : RegionName), ("candidate_vto_copy_79" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_18", "candidate_vadd_23", "candidate_vadd_25", "candidate_vadd_26", "candidate_vadd_27", "candidate_vcat_15", "candidate_vcat_16", "candidate_vdiv_1", "candidate_vdiv_2", "candidate_vmm_11", "candidate_vmm_12", "candidate_vmm_13", "candidate_vmul_50", "candidate_vmul_51"]

private def ports1 : List RegionName :=
  ["candidate_vmul_52", "candidate_vmul_53", "candidate_vmul_54", "candidate_vmul_55", "candidate_vmul_56", "candidate_vmul_57", "candidate_vmul_58", "candidate_vmul_59", "candidate_vmul_60", "candidate_vmul_61", "candidate_vmul_62", "candidate_vmul_63", "candidate_vpow_4", "candidate_vpow_5"]

private def ports2 : List RegionName :=
  ["candidate_vpow_6", "candidate_vpow_7", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsum_5", "candidate_vsum_6", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_70"]

private def ports3 : List RegionName :=
  ["candidate_vto_copy_71", "candidate_vto_copy_72", "candidate_vto_copy_73", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.CandidateWriteSource
