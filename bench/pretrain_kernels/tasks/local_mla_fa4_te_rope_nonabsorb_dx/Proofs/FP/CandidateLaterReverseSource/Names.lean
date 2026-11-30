import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateLaterReverseSource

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
  [[("r74_col" : RegName), ("r83_col" : RegName)],
   [("r74_group" : RegName), ("r83_group" : RegName)],
   [("r74_lane" : RegName), ("r83_lane" : RegName)],
   [("r74_left" : RegName), ("r83_left" : RegName)],
   [("r74_right" : RegName), ("r83_right" : RegName)],
   [("r74_row" : RegName), ("r83_row" : RegName)],
   [("r74_value" : RegName), ("r83_value" : RegName)],
   [("r75_col" : RegName), ("r84_col" : RegName)],
   [("r75_group" : RegName), ("r84_group" : RegName)],
   [("r75_lane" : RegName), ("r84_lane" : RegName)],
   [("r75_left" : RegName), ("r84_left" : RegName)],
   [("r75_right" : RegName), ("r84_right" : RegName)],
   [("r75_row" : RegName), ("r84_row" : RegName)],
   [("r75_value" : RegName), ("r84_value" : RegName)],
   [("r76_value" : RegName), ("r85_value" : RegName)],
   [("r76_z" : RegName), ("r85_z" : RegName)],
   [("r77_dot_grad" : RegName), ("r86_dot_grad" : RegName)],
   [("r77_lane" : RegName), ("r86_lane" : RegName)],
   [("r77_row_grad" : RegName), ("r86_row_grad" : RegName)],
   [("r77_row_values" : RegName), ("r86_row_values" : RegName)],
   [("r77_value" : RegName), ("r86_value" : RegName)],
   [("r77_weighted" : RegName), ("r86_weighted" : RegName)],
   [("r77_z" : RegName), ("r86_z" : RegName)],
   [("r78_value" : RegName), ("r87_value" : RegName)],
   [("r78_z" : RegName), ("r87_z" : RegName)],
   [("r79_value" : RegName), ("r88_value" : RegName)],
   [("r79_z" : RegName), ("r88_z" : RegName)],
   [("r80_col" : RegName), ("r89_col" : RegName)],
   [("r80_group" : RegName), ("r89_group" : RegName)],
   [("r80_lane" : RegName), ("r89_lane" : RegName)],
   [("r80_left" : RegName), ("r89_left" : RegName)],
   [("r80_right" : RegName), ("r89_right" : RegName)],
   [("r80_row" : RegName), ("r89_row" : RegName)],
   [("r80_value" : RegName), ("r89_value" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_6" : RegionName), ("candidate_vbmm_8" : RegionName)],
   [("candidate_vbmm_7" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vmul_21" : RegionName), ("candidate_vmul_25" : RegionName)],
   [("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_31" : RegionName)],
   [("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_33" : RegionName)],
   [("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_34" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vgt_1", "candidate_vmasked_fill_4", "candidate_vmm_4", "candidate_vmul_21", "candidate_vsoftmax_1", "candidate_vsoftmax_backward_data", "candidate_vto_copy_24", "candidate_vto_copy_26"]

private def ports1 : List RegionName :=
  ["candidate_vto_copy_27"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateLaterReverseSource
