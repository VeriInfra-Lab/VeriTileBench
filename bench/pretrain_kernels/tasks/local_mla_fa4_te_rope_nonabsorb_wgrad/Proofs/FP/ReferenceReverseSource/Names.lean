import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.ReferenceReverseSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_wgrad.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_nonabsorb_wgrad.WitnessInput.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r59_value" : RegName), ("r73_value" : RegName)],
   [("r59_z" : RegName), ("r73_z" : RegName)],
   [("r60_col" : RegName), ("r74_col" : RegName)],
   [("r60_lane" : RegName), ("r74_lane" : RegName)],
   [("r60_left" : RegName), ("r74_left" : RegName)],
   [("r60_right" : RegName), ("r74_right" : RegName)],
   [("r60_row" : RegName), ("r74_row" : RegName)],
   [("r60_value" : RegName), ("r74_value" : RegName)],
   [("r61_col" : RegName), ("r75_col" : RegName)],
   [("r61_group" : RegName), ("r75_group" : RegName)],
   [("r61_lane" : RegName), ("r75_lane" : RegName)],
   [("r61_left" : RegName), ("r75_left" : RegName)],
   [("r61_right" : RegName), ("r75_right" : RegName)],
   [("r61_row" : RegName), ("r75_row" : RegName)],
   [("r61_value" : RegName), ("r75_value" : RegName)],
   [("r62_col" : RegName), ("r76_col" : RegName)],
   [("r62_group" : RegName), ("r76_group" : RegName)],
   [("r62_lane" : RegName), ("r76_lane" : RegName)],
   [("r62_left" : RegName), ("r76_left" : RegName)],
   [("r62_right" : RegName), ("r76_right" : RegName)],
   [("r62_row" : RegName), ("r76_row" : RegName)],
   [("r62_value" : RegName), ("r76_value" : RegName)],
   [("r63_value" : RegName), ("r77_value" : RegName)],
   [("r63_z" : RegName), ("r77_z" : RegName)],
   [("r64_dot_grad" : RegName), ("r78_dot_grad" : RegName)],
   [("r64_lane" : RegName), ("r78_lane" : RegName)],
   [("r64_row_grad" : RegName), ("r78_row_grad" : RegName)],
   [("r64_row_values" : RegName), ("r78_row_values" : RegName)],
   [("r64_value" : RegName), ("r78_value" : RegName)],
   [("r64_weighted" : RegName), ("r78_weighted" : RegName)],
   [("r64_z" : RegName), ("r78_z" : RegName)],
   [("r65_value" : RegName), ("r79_value" : RegName)],
   [("r65_z" : RegName), ("r79_z" : RegName)],
   [("r66_value" : RegName), ("r80_value" : RegName)],
   [("r66_z" : RegName), ("r80_z" : RegName)],
   [("r67_col" : RegName), ("r81_col" : RegName)],
   [("r67_group" : RegName), ("r81_group" : RegName)],
   [("r67_lane" : RegName), ("r81_lane" : RegName)],
   [("r67_left" : RegName), ("r81_left" : RegName)],
   [("r67_right" : RegName), ("r81_right" : RegName)],
   [("r67_row" : RegName), ("r81_row" : RegName)],
   [("r67_value" : RegName), ("r81_value" : RegName)],
   [("r68_value" : RegName), ("r82_value" : RegName)],
   [("r68_z" : RegName), ("r82_z" : RegName)],
   [("r69_col" : RegName), ("r83_col" : RegName)],
   [("r69_lane" : RegName), ("r83_lane" : RegName)],
   [("r69_left" : RegName), ("r83_left" : RegName)],
   [("r69_right" : RegName), ("r83_right" : RegName)],
   [("r69_row" : RegName), ("r83_row" : RegName)],
   [("r69_value" : RegName), ("r83_value" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("vbmm_2" : RegionName), ("vbmm_4" : RegionName), ("vbmm_6" : RegionName)],
   [("vbmm_3" : RegionName), ("vbmm_5" : RegionName)],
   [("vcat_2" : RegionName), ("vcat_4" : RegionName), ("vcat_6" : RegionName)],
   [("vmul_20" : RegionName), ("vmul_26" : RegionName)],
   [("vto_copy_20" : RegionName), ("vto_copy_24" : RegionName), ("vto_copy_28" : RegionName)],
   [("vto_copy_22" : RegionName), ("vto_copy_26" : RegionName)],
   [("vto_copy_23" : RegionName), ("vto_copy_27" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["input1", "out", "vbmm_2", "vbmm_3", "vbmm_4", "vcat_2", "vcat_4", "vmm_3", "vmm_5", "vmm_6", "vmul_20", "vsoftmax"]

private def ports1 : List RegionName :=
  ["vsoftmax_backward_data", "vto_copy_20", "vto_copy_22", "vto_copy_23", "vto_copy_24", "vto_copy_6"]

private def ports : List RegionName :=
  ports0 ++ ports1

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.ReferenceReverseSource
