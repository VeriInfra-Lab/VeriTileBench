import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateKeyRmsSource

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
  [[("r168_value" : RegName), ("r228_value" : RegName)],
   [("r168_z" : RegName), ("r228_z" : RegName)],
   [("r169_value" : RegName), ("r229_value" : RegName)],
   [("r169_z" : RegName), ("r229_z" : RegName)],
   [("r170_value" : RegName), ("r230_value" : RegName)],
   [("r170_z" : RegName), ("r230_z" : RegName)],
   [("r171_value" : RegName), ("r231_value" : RegName)],
   [("r171_z" : RegName), ("r231_z" : RegName)],
   [("r172_lane" : RegName), ("r232_lane" : RegName)],
   [("r172_value" : RegName), ("r232_value" : RegName)],
   [("r172_z" : RegName), ("r232_z" : RegName)],
   [("r173_value" : RegName), ("r233_value" : RegName)],
   [("r173_z" : RegName), ("r233_z" : RegName)],
   [("r174_value" : RegName), ("r234_value" : RegName)],
   [("r174_z" : RegName), ("r234_z" : RegName)],
   [("r175_value" : RegName), ("r235_value" : RegName)],
   [("r175_z" : RegName), ("r235_z" : RegName)],
   [("r176_value" : RegName), ("r236_value" : RegName)],
   [("r176_z" : RegName), ("r236_z" : RegName)],
   [("r177_value" : RegName), ("r237_value" : RegName)],
   [("r177_z" : RegName), ("r237_z" : RegName)],
   [("r178_value" : RegName), ("r238_value" : RegName)],
   [("r178_z" : RegName), ("r238_z" : RegName)],
   [("r179_value" : RegName), ("r239_value" : RegName)],
   [("r179_z" : RegName), ("r239_z" : RegName)],
   [("r180_value" : RegName), ("r240_value" : RegName)],
   [("r180_z" : RegName), ("r240_z" : RegName)],
   [("r181_value" : RegName), ("r241_value" : RegName)],
   [("r181_z" : RegName), ("r241_z" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_22" : RegionName), ("candidate_vadd_26" : RegionName)],
   [("candidate_vdiv_1" : RegionName), ("candidate_vdiv_2" : RegionName)],
   [("candidate_vmm_12" : RegionName), ("candidate_vselect_backward" : RegionName)],
   [("candidate_vmul_35" : RegionName), ("candidate_vmul_57" : RegionName)],
   [("candidate_vmul_36" : RegionName), ("candidate_vmul_58" : RegionName)],
   [("candidate_vmul_37" : RegionName), ("candidate_vmul_59" : RegionName)],
   [("candidate_vmul_38" : RegionName), ("candidate_vmul_60" : RegionName)],
   [("candidate_vmul_39" : RegionName), ("candidate_vmul_61" : RegionName)],
   [("candidate_vmul_40" : RegionName), ("candidate_vmul_62" : RegionName)],
   [("candidate_vmul_41" : RegionName), ("candidate_vmul_63" : RegionName)],
   [("candidate_vpow_4" : RegionName), ("candidate_vpow_6" : RegionName)],
   [("candidate_vpow_5" : RegionName), ("candidate_vpow_7" : RegionName)],
   [("candidate_vrsqrt" : RegionName), ("candidate_vrsqrt_1" : RegionName)],
   [("candidate_vsum_2" : RegionName), ("candidate_vsum_6" : RegionName)],
   [("candidate_vto_copy_1" : RegionName), ("candidate_vto_copy_4" : RegionName)],
   [("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_20" : RegionName)],
   [("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_72" : RegionName)],
   [("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_73" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_26", "candidate_vdiv_2", "candidate_vmm_12", "candidate_vmul_57", "candidate_vmul_58", "candidate_vmul_59", "candidate_vmul_60", "candidate_vmul_61", "candidate_vmul_62", "candidate_vmul_63", "candidate_vpow_6", "candidate_vpow_7"]

private def ports1 : List RegionName :=
  ["candidate_vrsqrt", "candidate_vsum_6", "candidate_vto_copy_1", "candidate_vto_copy_18", "candidate_vto_copy_72", "candidate_vto_copy_73"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.CandidateKeyRmsSource
