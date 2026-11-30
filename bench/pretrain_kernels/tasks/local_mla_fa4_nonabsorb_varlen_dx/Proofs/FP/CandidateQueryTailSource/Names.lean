import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateQueryTailSource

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
  [[("r184_col" : RegName), ("r227_col" : RegName)],
   [("r184_lane" : RegName), ("r227_lane" : RegName)],
   [("r184_left" : RegName), ("r227_left" : RegName)],
   [("r184_right" : RegName), ("r227_right" : RegName)],
   [("r184_row" : RegName), ("r227_row" : RegName)],
   [("r184_value" : RegName), ("r227_value" : RegName)],
   [("r185_value" : RegName), ("r228_value" : RegName)],
   [("r185_z" : RegName), ("r228_z" : RegName)],
   [("r186_value" : RegName), ("r229_value" : RegName)],
   [("r186_z" : RegName), ("r229_z" : RegName)],
   [("r187_value" : RegName), ("r230_value" : RegName)],
   [("r187_z" : RegName), ("r230_z" : RegName)],
   [("r188_value" : RegName), ("r231_value" : RegName)],
   [("r188_z" : RegName), ("r231_z" : RegName)],
   [("r189_lane" : RegName), ("r232_lane" : RegName)],
   [("r189_value" : RegName), ("r232_value" : RegName)],
   [("r189_z" : RegName), ("r232_z" : RegName)],
   [("r190_value" : RegName), ("r233_value" : RegName)],
   [("r190_z" : RegName), ("r233_z" : RegName)],
   [("r191_value" : RegName), ("r234_value" : RegName)],
   [("r191_z" : RegName), ("r234_z" : RegName)],
   [("r192_value" : RegName), ("r235_value" : RegName)],
   [("r192_z" : RegName), ("r235_z" : RegName)],
   [("r193_value" : RegName), ("r236_value" : RegName)],
   [("r193_z" : RegName), ("r236_z" : RegName)],
   [("r194_value" : RegName), ("r237_value" : RegName)],
   [("r194_z" : RegName), ("r237_z" : RegName)],
   [("r195_value" : RegName), ("r238_value" : RegName)],
   [("r195_z" : RegName), ("r238_z" : RegName)],
   [("r196_value" : RegName), ("r239_value" : RegName)],
   [("r196_z" : RegName), ("r239_z" : RegName)],
   [("r197_value" : RegName), ("r240_value" : RegName)],
   [("r197_z" : RegName), ("r240_z" : RegName)],
   [("r198_value" : RegName), ("r241_value" : RegName)],
   [("r198_z" : RegName), ("r241_z" : RegName)],
   [("r199_col" : RegName), ("r242_col" : RegName)],
   [("r199_lane" : RegName), ("r242_lane" : RegName)],
   [("r199_left" : RegName), ("r242_left" : RegName)],
   [("r199_right" : RegName), ("r242_right" : RegName)],
   [("r199_row" : RegName), ("r242_row" : RegName)],
   [("r199_value" : RegName), ("r242_value" : RegName)],
   [("r200_value" : RegName), ("r243_value" : RegName)],
   [("r200_z" : RegName), ("r243_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_23" : RegionName), ("candidate_vadd_26" : RegionName)],
   [("candidate_vadd_24" : RegionName), ("candidate_vadd_27" : RegionName)],
   [("candidate_vcat_15" : RegionName), ("candidate_vcat_9" : RegionName)],
   [("candidate_vmm_11" : RegionName), ("candidate_vmm_5" : RegionName)],
   [("candidate_vmm_12" : RegionName), ("candidate_vmm_6" : RegionName)],
   [("candidate_vmm_13" : RegionName), ("candidate_vmm_7" : RegionName)],
   [("candidate_vmul_42" : RegionName), ("candidate_vmul_57" : RegionName)],
   [("candidate_vmul_43" : RegionName), ("candidate_vmul_58" : RegionName)],
   [("candidate_vmul_44" : RegionName), ("candidate_vmul_59" : RegionName)],
   [("candidate_vmul_45" : RegionName), ("candidate_vmul_60" : RegionName)],
   [("candidate_vmul_46" : RegionName), ("candidate_vmul_61" : RegionName)],
   [("candidate_vmul_47" : RegionName), ("candidate_vmul_62" : RegionName)],
   [("candidate_vmul_48" : RegionName), ("candidate_vmul_63" : RegionName)],
   [("candidate_vsum_3" : RegionName), ("candidate_vsum_6" : RegionName)],
   [("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_72" : RegionName)],
   [("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_73" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_26", "candidate_vadd_27", "candidate_vcat_15", "candidate_vdiv_2", "candidate_vmm_11", "candidate_vmm_12", "candidate_vmm_13", "candidate_vmul_57", "candidate_vmul_58", "candidate_vmul_59", "candidate_vmul_60", "candidate_vmul_61"]

private def ports1 : List RegionName :=
  ["candidate_vmul_62", "candidate_vmul_63", "candidate_vpow_6", "candidate_vpow_7", "candidate_vrsqrt", "candidate_vsum_6", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_2", "candidate_vto_copy_72", "candidate_vto_copy_73"]

private def ports2 : List RegionName :=
  ["out"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateQueryTailSource
