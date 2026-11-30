import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedGradientJoin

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

private def registers : List (RegName × RegName) :=
  [(("r184_value" : RegName), ("r188_value" : RegName)),
   (("r184_z" : RegName), ("r188_z" : RegName)),
   (("r185_value" : RegName), ("r189_value" : RegName)),
   (("r185_z" : RegName), ("r189_z" : RegName)),
   (("r188_value" : RegName), ("r184_value" : RegName)),
   (("r188_z" : RegName), ("r184_z" : RegName)),
   (("r189_value" : RegName), ("r185_value" : RegName)),
   (("r189_z" : RegName), ("r185_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vcat_11" : RegionName), ("candidate_vcat_13" : RegionName)),
   (("candidate_vcat_12" : RegionName), ("candidate_vcat_11" : RegionName)),
   (("candidate_vcat_13" : RegionName), ("candidate_vcat_12" : RegionName)),
   (("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_68" : RegionName)),
   (("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_69" : RegionName)),
   (("candidate_vto_copy_52" : RegionName), ("candidate_vto_copy_44" : RegionName)),
   (("candidate_vto_copy_53" : RegionName), ("candidate_vto_copy_45" : RegionName)),
   (("candidate_vto_copy_60" : RegionName), ("candidate_vto_copy_52" : RegionName)),
   (("candidate_vto_copy_61" : RegionName), ("candidate_vto_copy_53" : RegionName)),
   (("candidate_vto_copy_68" : RegionName), ("candidate_vto_copy_60" : RegionName)),
   (("candidate_vto_copy_69" : RegionName), ("candidate_vto_copy_61" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vcat_12", "candidate_vcat_13", "candidate_vto_copy_52", "candidate_vto_copy_53", "candidate_vto_copy_60", "candidate_vto_copy_61", "candidate_vto_copy_68", "candidate_vto_copy_69"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedGradientJoin
