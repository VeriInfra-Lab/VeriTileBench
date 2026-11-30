import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullQuerySource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_thd_absorb_fwd.Kernels.original.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_thd_absorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  [(("r48_value" : RegName), ("r61_value" : RegName)),
   (("r48_z" : RegName), ("r61_z" : RegName)),
   (("r49_value" : RegName), ("r62_value" : RegName)),
   (("r49_z" : RegName), ("r62_z" : RegName)),
   (("r50_value" : RegName), ("r63_value" : RegName)),
   (("r50_z" : RegName), ("r63_z" : RegName)),
   (("r51_value" : RegName), ("r64_value" : RegName)),
   (("r51_z" : RegName), ("r64_z" : RegName)),
   (("r52_value" : RegName), ("r65_value" : RegName)),
   (("r52_z" : RegName), ("r65_z" : RegName)),
   (("r53_value" : RegName), ("r66_value" : RegName)),
   (("r53_z" : RegName), ("r66_z" : RegName)),
   (("r54_value" : RegName), ("r67_value" : RegName)),
   (("r54_z" : RegName), ("r67_z" : RegName)),
   (("r61_value" : RegName), ("r48_value" : RegName)),
   (("r61_z" : RegName), ("r48_z" : RegName)),
   (("r62_value" : RegName), ("r49_value" : RegName)),
   (("r62_z" : RegName), ("r49_z" : RegName)),
   (("r63_value" : RegName), ("r50_value" : RegName)),
   (("r63_z" : RegName), ("r50_z" : RegName)),
   (("r64_value" : RegName), ("r51_value" : RegName)),
   (("r64_z" : RegName), ("r51_z" : RegName)),
   (("r65_value" : RegName), ("r52_value" : RegName)),
   (("r65_z" : RegName), ("r52_z" : RegName)),
   (("r66_value" : RegName), ("r53_value" : RegName)),
   (("r66_z" : RegName), ("r53_z" : RegName)),
   (("r67_value" : RegName), ("r54_value" : RegName)),
   (("r67_z" : RegName), ("r54_z" : RegName))]

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vadd_4" : RegionName), ("vadd_5" : RegionName)),
   (("candidate_vcat_4" : RegionName), ("vcat_5" : RegionName)),
   (("candidate_vmm_1" : RegionName), ("vmm_1" : RegionName)),
   (("candidate_vmul_13" : RegionName), ("vmul_17" : RegionName)),
   (("candidate_vmul_14" : RegionName), ("vmul_18" : RegionName)),
   (("candidate_vmul_15" : RegionName), ("vmul_19" : RegionName)),
   (("candidate_vmul_16" : RegionName), ("vmul_20" : RegionName)),
   (("candidate_vsub_4" : RegionName), ("vsub_4" : RegionName)),
   (("candidate_vto_copy_14" : RegionName), ("vto_copy_17" : RegionName)),
   (("candidate_vto_copy_15" : RegionName), ("vto_copy_18" : RegionName)),
   (("vadd_5" : RegionName), ("candidate_vadd_4" : RegionName)),
   (("vcat_5" : RegionName), ("candidate_vcat_4" : RegionName)),
   (("vmm_1" : RegionName), ("candidate_vmm_1" : RegionName)),
   (("vmul_17" : RegionName), ("candidate_vmul_13" : RegionName)),
   (("vmul_18" : RegionName), ("candidate_vmul_14" : RegionName)),
   (("vmul_19" : RegionName), ("candidate_vmul_15" : RegionName)),
   (("vmul_20" : RegionName), ("candidate_vmul_16" : RegionName)),
   (("vsub_4" : RegionName), ("candidate_vsub_4" : RegionName)),
   (("vto_copy_17" : RegionName), ("candidate_vto_copy_14" : RegionName)),
   (("vto_copy_18" : RegionName), ("candidate_vto_copy_15" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["vadd_5", "vcat_5", "vmm_1", "vmul_17", "vmul_18", "vmul_19", "vmul_20", "vsub_4", "vto_copy_17", "vto_copy_18"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_wgrad.FullQuerySource
