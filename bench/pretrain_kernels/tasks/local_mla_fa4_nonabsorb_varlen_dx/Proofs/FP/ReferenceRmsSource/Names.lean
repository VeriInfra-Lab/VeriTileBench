import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceRmsSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_cp_nonabsorb_dx.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  [[("r113_value" : RegName), ("r128_value" : RegName), ("r125_value" : RegName), ("r122_value" : RegName), ("r119_value" : RegName), ("r116_value" : RegName)],
   [("r113_z" : RegName), ("r128_z" : RegName), ("r125_z" : RegName), ("r122_z" : RegName), ("r119_z" : RegName), ("r116_z" : RegName)],
   [("r114_value" : RegName), ("r129_value" : RegName), ("r126_value" : RegName), ("r123_value" : RegName), ("r120_value" : RegName), ("r117_value" : RegName)],
   [("r114_z" : RegName), ("r129_z" : RegName), ("r126_z" : RegName), ("r123_z" : RegName), ("r120_z" : RegName), ("r117_z" : RegName)],
   [("r115_value" : RegName), ("r130_value" : RegName), ("r127_value" : RegName), ("r124_value" : RegName), ("r121_value" : RegName), ("r118_value" : RegName)],
   [("r115_z" : RegName), ("r130_z" : RegName), ("r127_z" : RegName), ("r124_z" : RegName), ("r121_z" : RegName), ("r118_z" : RegName)],
   [("r117_lane" : RegName), ("r120_lane" : RegName)]]

private def regionCycles : List (List RegionName) :=
  [[("vadd_11" : RegionName), ("vadd_12" : RegionName)],
   [("vadd_13" : RegionName), ("vadd_14" : RegionName)],
   [("vcat_10" : RegionName), ("vcat_11" : RegionName)],
   [("vdiv_1" : RegionName), ("vdiv_2" : RegionName)],
   [("vmul_31" : RegionName), ("vmul_39" : RegionName), ("vmul_35" : RegionName)],
   [("vmul_32" : RegionName), ("vmul_40" : RegionName), ("vmul_36" : RegionName)],
   [("vmul_33" : RegionName), ("vmul_41" : RegionName), ("vmul_37" : RegionName)],
   [("vmul_34" : RegionName), ("vmul_38" : RegionName)],
   [("vpow_4" : RegionName), ("vpow_6" : RegionName), ("vpow_5" : RegionName)],
   [("vto_copy_20" : RegionName), ("vto_copy_22" : RegionName)],
   [("vto_copy_26" : RegionName), ("vto_copy_28" : RegionName)],
   [("vto_copy_27" : RegionName), ("vto_copy_29" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["vadd_12", "vadd_14", "vcat_11", "vdiv_2", "vmm_6", "vmul_35", "vmul_36", "vmul_37", "vmul_38", "vmul_39", "vmul_40", "vmul_41"]

private def ports1 : List RegionName :=
  ["vpow_5", "vpow_6", "vrsqrt_1", "vsum_2", "vto_copy_22", "vto_copy_28", "vto_copy_29", "vto_copy_4"]

private def ports : List RegionName :=
  ports0 ++ ports1

def former (r : RegionName) : Nat :=
  if r ∈ ports then sourceBounds names limits r else 1048576

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  simp [former, used]

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceRmsSource
