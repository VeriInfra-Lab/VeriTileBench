import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceMaskSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_nonabsorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r28_value" : RegName), ("r40_value" : RegName)),
   (("r28_z" : RegName), ("r40_z" : RegName)),
   (("r29_value" : RegName), ("r37_value" : RegName)),
   (("r29_z" : RegName), ("r37_z" : RegName)),
   (("r30_value" : RegName), ("r38_value" : RegName)),
   (("r30_z" : RegName), ("r38_z" : RegName)),
   (("r31_value" : RegName), ("r39_value" : RegName)),
   (("r31_z" : RegName), ("r39_z" : RegName)),
   (("r32_lane" : RegName), ("r36_lane" : RegName)),
   (("r32_value" : RegName), ("r28_value" : RegName)),
   (("r32_z" : RegName), ("r28_z" : RegName)),
   (("r33_value" : RegName), ("r29_value" : RegName)),
   (("r33_z" : RegName), ("r29_z" : RegName)),
   (("r34_value" : RegName), ("r30_value" : RegName)),
   (("r34_z" : RegName), ("r30_z" : RegName)),
   (("r35_value" : RegName), ("r31_value" : RegName)),
   (("r35_z" : RegName), ("r31_z" : RegName)),
   (("r36_lane" : RegName), ("r32_lane" : RegName)),
   (("r36_value" : RegName), ("r32_value" : RegName)),
   (("r36_z" : RegName), ("r32_z" : RegName)),
   (("r37_value" : RegName), ("r33_value" : RegName)),
   (("r37_z" : RegName), ("r33_z" : RegName)),
   (("r38_value" : RegName), ("r34_value" : RegName)),
   (("r38_z" : RegName), ("r34_z" : RegName)),
   (("r39_value" : RegName), ("r35_value" : RegName)),
   (("r39_z" : RegName), ("r35_z" : RegName)),
   (("r40_value" : RegName), ("r36_value" : RegName)),
   (("r40_z" : RegName), ("r36_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("vadd_2" : RegionName), ("vcat" : RegionName)),
   (("vcat" : RegionName), ("vadd_2" : RegionName)),
   (("vcat_2" : RegionName), ("vcat_3" : RegionName)),
   (("vcat_3" : RegionName), ("vcat_2" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vadd_2", "vbitwise_and", "vcat_3", "vcumsum_1", "veq", "vne", "vsub", "vsub_1", "vtril", "vwhere"]

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.ReferenceMaskSource
