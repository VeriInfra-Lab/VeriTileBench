import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierReverseSource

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
  [[("r100_value" : RegName), ("r88_value" : RegName)],
   [("r100_z" : RegName), ("r88_z" : RegName)],
   [("r101_value" : RegName), ("r89_value" : RegName)],
   [("r101_z" : RegName), ("r89_z" : RegName)],
   [("r102_col" : RegName), ("r90_col" : RegName)],
   [("r102_group" : RegName), ("r90_group" : RegName)],
   [("r102_lane" : RegName), ("r90_lane" : RegName)],
   [("r102_left" : RegName), ("r90_left" : RegName)],
   [("r102_right" : RegName), ("r90_right" : RegName)],
   [("r102_row" : RegName), ("r90_row" : RegName)],
   [("r102_value" : RegName), ("r90_value" : RegName)],
   [("r84_col" : RegName), ("r96_col" : RegName)],
   [("r84_group" : RegName), ("r96_group" : RegName)],
   [("r84_lane" : RegName), ("r96_lane" : RegName)],
   [("r84_left" : RegName), ("r96_left" : RegName)],
   [("r84_right" : RegName), ("r96_right" : RegName)],
   [("r84_row" : RegName), ("r96_row" : RegName)],
   [("r84_value" : RegName), ("r96_value" : RegName)],
   [("r85_col" : RegName), ("r97_col" : RegName)],
   [("r85_group" : RegName), ("r97_group" : RegName)],
   [("r85_lane" : RegName), ("r97_lane" : RegName)],
   [("r85_left" : RegName), ("r97_left" : RegName)],
   [("r85_right" : RegName), ("r97_right" : RegName)],
   [("r85_row" : RegName), ("r97_row" : RegName)],
   [("r85_value" : RegName), ("r97_value" : RegName)],
   [("r86_value" : RegName), ("r98_value" : RegName)],
   [("r86_z" : RegName), ("r98_z" : RegName)],
   [("r87_dot_grad" : RegName), ("r99_dot_grad" : RegName)],
   [("r87_lane" : RegName), ("r99_lane" : RegName)],
   [("r87_row_grad" : RegName), ("r99_row_grad" : RegName)],
   [("r87_row_values" : RegName), ("r99_row_values" : RegName)],
   [("r87_value" : RegName), ("r99_value" : RegName)],
   [("r87_weighted" : RegName), ("r99_weighted" : RegName)],
   [("r87_z" : RegName), ("r99_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vbmm_1" : RegionName), ("candidate_vbmm_3" : RegionName)],
   [("candidate_vbmm_10" : RegionName), ("candidate_vbmm_13" : RegionName)],
   [("candidate_vbmm_11" : RegionName), ("candidate_vbmm_14" : RegionName)],
   [("candidate_vbmm_12" : RegionName), ("candidate_vbmm_9" : RegionName)],
   [("candidate_vmul_22" : RegionName), ("candidate_vmul_26" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_28" : RegionName)],
   [("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_30" : RegionName)],
   [("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_37" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vbmm_1", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_9", "candidate_vgt", "candidate_vmasked_fill_5", "candidate_vmm_4", "candidate_vmul_22", "candidate_vsoftmax", "candidate_vsoftmax_backward_data_1", "candidate_vto_copy_21", "candidate_vto_copy_23"]

private def ports1 : List RegionName :=
  ["candidate_vto_copy_29"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.CandidateEarlierReverseSource
