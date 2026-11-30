import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_wgrad.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r53_value" : RegName), ("r62_value" : RegName), ("r71_value" : RegName), ("r80_value" : RegName)],
   [("r53_z" : RegName), ("r62_z" : RegName), ("r71_z" : RegName), ("r80_z" : RegName)],
   [("r54_value" : RegName), ("r63_value" : RegName), ("r72_value" : RegName), ("r81_value" : RegName)],
   [("r54_z" : RegName), ("r63_z" : RegName), ("r72_z" : RegName), ("r81_z" : RegName)],
   [("r55_col" : RegName), ("r64_col" : RegName)],
   [("r55_group" : RegName), ("r64_group" : RegName)],
   [("r55_lane" : RegName), ("r64_lane" : RegName)],
   [("r55_left" : RegName), ("r64_left" : RegName)],
   [("r55_right" : RegName), ("r64_right" : RegName)],
   [("r55_row" : RegName), ("r64_row" : RegName)],
   [("r55_value" : RegName), ("r64_value" : RegName), ("r73_value" : RegName), ("r82_value" : RegName)],
   [("r56_value" : RegName), ("r65_value" : RegName), ("r74_value" : RegName)],
   [("r56_z" : RegName), ("r65_z" : RegName)],
   [("r57_value" : RegName), ("r66_value" : RegName), ("r75_value" : RegName)],
   [("r57_z" : RegName), ("r66_z" : RegName), ("r75_z" : RegName)],
   [("r58_value" : RegName), ("r67_value" : RegName), ("r76_value" : RegName)],
   [("r58_z" : RegName), ("r67_z" : RegName), ("r76_z" : RegName)],
   [("r59_value" : RegName), ("r68_value" : RegName), ("r77_value" : RegName)],
   [("r59_z" : RegName), ("r68_z" : RegName), ("r77_z" : RegName)],
   [("r60_value" : RegName), ("r69_value" : RegName), ("r78_value" : RegName)],
   [("r60_z" : RegName), ("r69_z" : RegName), ("r78_z" : RegName)],
   [("r61_lane" : RegName), ("r70_lane" : RegName)],
   [("r61_maximum" : RegName), ("r70_maximum" : RegName)],
   [("r61_row_values" : RegName), ("r70_row_values" : RegName)],
   [("r61_total" : RegName), ("r70_total" : RegName)],
   [("r61_value" : RegName), ("r70_value" : RegName), ("r79_value" : RegName)],
   [("r61_weights" : RegName), ("r70_weights" : RegName)],
   [("r61_z" : RegName), ("r70_z" : RegName), ("r79_z" : RegName)],
   [("r64_z" : RegName), ("r73_z" : RegName)],
   [("r65_col" : RegName), ("r74_col" : RegName)],
   [("r65_group" : RegName), ("r74_group" : RegName)],
   [("r65_lane" : RegName), ("r74_lane" : RegName)],
   [("r65_left" : RegName), ("r74_left" : RegName)],
   [("r65_right" : RegName), ("r74_right" : RegName)],
   [("r65_row" : RegName), ("r74_row" : RegName)],
   [("r71_lane" : RegName), ("r80_lane" : RegName)],
   [("r71_maximum" : RegName), ("r80_maximum" : RegName)],
   [("r71_row_values" : RegName), ("r80_row_values" : RegName)],
   [("r71_total" : RegName), ("r80_total" : RegName)],
   [("r71_weights" : RegName), ("r80_weights" : RegName)],
   [("r73_col" : RegName), ("r82_col" : RegName)],
   [("r73_lane" : RegName), ("r82_lane" : RegName)],
   [("r73_left" : RegName), ("r82_left" : RegName)],
   [("r73_right" : RegName), ("r82_right" : RegName)],
   [("r73_row" : RegName), ("r82_row" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)],
   [("candidate_vbmm_2" : RegionName), ("candidate_vbmm_4" : RegionName), ("candidate_vbmm_6" : RegionName)],
   [("candidate_vmul_19" : RegionName), ("candidate_vmul_23" : RegionName)],
   [("candidate_vmul_20" : RegionName), ("candidate_vmul_24" : RegionName)],
   [("candidate_vsub" : RegionName), ("candidate_vsub_2" : RegionName)],
   [("candidate_vsub_1" : RegionName), ("candidate_vsub_3" : RegionName)],
   [("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_30" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_28" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_29" : RegionName)],
   [("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_31" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_32" : RegionName)],
   [("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_33" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_6", "candidate_vadd_7", "candidate_vbmm_2", "candidate_vbmm_4", "candidate_vcat_2", "candidate_vcat_3", "candidate_vgt", "candidate_vgt_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmm_4", "candidate_vmul_19"]

private def ports1 : List RegionName :=
  ["candidate_vmul_20", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_6"]

private def ports2 : List RegionName :=
  ["input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateAttentionSource
