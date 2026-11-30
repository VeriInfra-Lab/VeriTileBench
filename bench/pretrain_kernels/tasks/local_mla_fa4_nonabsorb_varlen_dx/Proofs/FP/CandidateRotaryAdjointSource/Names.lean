import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateRotaryAdjointSource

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
  [[("r147_value" : RegName), ("r190_value" : RegName)],
   [("r147_z" : RegName), ("r190_z" : RegName)],
   [("r148_value" : RegName), ("r191_value" : RegName)],
   [("r148_z" : RegName), ("r191_z" : RegName)],
   [("r149_value" : RegName), ("r192_value" : RegName)],
   [("r149_z" : RegName), ("r192_z" : RegName)],
   [("r150_value" : RegName), ("r193_value" : RegName)],
   [("r150_z" : RegName), ("r193_z" : RegName)],
   [("r151_value" : RegName), ("r194_value" : RegName)],
   [("r151_z" : RegName), ("r194_z" : RegName)],
   [("r152_value" : RegName), ("r195_value" : RegName)],
   [("r152_z" : RegName), ("r195_z" : RegName)],
   [("r153_value" : RegName), ("r196_value" : RegName)],
   [("r153_z" : RegName), ("r196_z" : RegName)],
   [("r154_value" : RegName), ("r197_value" : RegName)],
   [("r154_z" : RegName), ("r197_z" : RegName)],
   [("r155_value" : RegName), ("r198_value" : RegName)],
   [("r155_z" : RegName), ("r198_z" : RegName)],
   [("r156_value" : RegName), ("r199_value" : RegName)],
   [("r156_z" : RegName), ("r199_z" : RegName)],
   [("r157_value" : RegName), ("r200_value" : RegName)],
   [("r157_z" : RegName), ("r200_z" : RegName)],
   [("r158_value" : RegName), ("r201_value" : RegName)],
   [("r158_z" : RegName), ("r201_z" : RegName)],
   [("r159_value" : RegName), ("r202_value" : RegName)],
   [("r159_z" : RegName), ("r202_z" : RegName)],
   [("r160_value" : RegName), ("r203_value" : RegName)],
   [("r160_z" : RegName), ("r203_z" : RegName)],
   [("r161_value" : RegName), ("r204_value" : RegName)],
   [("r161_z" : RegName), ("r204_z" : RegName)],
   [("r162_value" : RegName), ("r205_value" : RegName)],
   [("r162_z" : RegName), ("r205_z" : RegName)],
   [("r163_value" : RegName), ("r206_value" : RegName)],
   [("r163_z" : RegName), ("r206_z" : RegName)],
   [("r164_value" : RegName), ("r207_value" : RegName)],
   [("r164_z" : RegName), ("r207_z" : RegName)],
   [("r165_value" : RegName), ("r208_value" : RegName)],
   [("r165_z" : RegName), ("r208_z" : RegName)],
   [("r166_value" : RegName), ("r209_value" : RegName)],
   [("r166_z" : RegName), ("r209_z" : RegName)],
   [("r167_value" : RegName), ("r210_value" : RegName)],
   [("r167_z" : RegName), ("r210_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_14" : RegionName), ("candidate_vcat_11" : RegionName)],
   [("candidate_vadd_16" : RegionName), ("candidate_vadd_22" : RegionName), ("candidate_vadd_19" : RegionName)],
   [("candidate_vadd_17" : RegionName), ("candidate_vadd_23" : RegionName), ("candidate_vadd_20" : RegionName)],
   [("candidate_vadd_18" : RegionName), ("candidate_vadd_24" : RegionName), ("candidate_vadd_21" : RegionName)],
   [("candidate_vcat_15" : RegionName), ("candidate_vcat_9" : RegionName)],
   [("candidate_vmul_27" : RegionName), ("candidate_vmul_42" : RegionName)],
   [("candidate_vmul_28" : RegionName), ("candidate_vmul_43" : RegionName)],
   [("candidate_vmul_29" : RegionName), ("candidate_vmul_44" : RegionName)],
   [("candidate_vmul_30" : RegionName), ("candidate_vmul_45" : RegionName)],
   [("candidate_vmul_31" : RegionName), ("candidate_vmul_46" : RegionName)],
   [("candidate_vmul_32" : RegionName), ("candidate_vmul_47" : RegionName)],
   [("candidate_vmul_33" : RegionName), ("candidate_vmul_48" : RegionName)],
   [("candidate_vmul_34" : RegionName), ("candidate_vmul_49" : RegionName)],
   [("candidate_vslice_backward" : RegionName), ("candidate_vslice_backward_9" : RegionName)],
   [("candidate_vslice_backward_1" : RegionName), ("candidate_vslice_backward_10" : RegionName)],
   [("candidate_vslice_backward_11" : RegionName), ("candidate_vslice_backward_2" : RegionName)],
   [("candidate_vslice_backward_12" : RegionName), ("candidate_vslice_backward_3" : RegionName)],
   [("candidate_vsum_1" : RegionName), ("candidate_vsum_4" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_19", "candidate_vadd_20", "candidate_vadd_21", "candidate_vadd_22", "candidate_vadd_23", "candidate_vadd_24", "candidate_vcat_11", "candidate_vcat_15", "candidate_vmul_42", "candidate_vmul_43", "candidate_vmul_44", "candidate_vmul_45"]

private def ports1 : List RegionName :=
  ["candidate_vmul_46", "candidate_vmul_47", "candidate_vmul_48", "candidate_vmul_49", "candidate_vneg", "candidate_vneg_1", "candidate_vslice_backward", "candidate_vslice_backward_1", "candidate_vslice_backward_2", "candidate_vslice_backward_3", "candidate_vsum_4", "candidate_vto_copy_14"]

private def ports2 : List RegionName :=
  ["candidate_vto_copy_15"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateRotaryAdjointSource
