import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_absorb_reuse_varlen_dx.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registers : List (RegName × RegName) :=
  []

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_19" : RegionName)),
   (("candidate_vto_copy_19" : RegionName), ("candidate_vto_copy_5" : RegionName)),
   (("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_21" : RegionName)),
   (("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_22" : RegionName)),
   (("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_23" : RegionName)),
   (("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_24" : RegionName)),
   (("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_25" : RegionName)),
   (("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_26" : RegionName)),
   (("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_27" : RegionName)),
   (("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_28" : RegionName)),
   (("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_29" : RegionName)),
   (("candidate_vto_copy_29" : RegionName), ("candidate_vto_copy_30" : RegionName)),
   (("candidate_vto_copy_30" : RegionName), ("candidate_vto_copy_31" : RegionName)),
   (("candidate_vto_copy_31" : RegionName), ("candidate_vto_copy_32" : RegionName)),
   (("candidate_vto_copy_32" : RegionName), ("candidate_vto_copy_33" : RegionName)),
   (("candidate_vto_copy_33" : RegionName), ("candidate_vto_copy_34" : RegionName)),
   (("candidate_vto_copy_34" : RegionName), ("candidate_vto_copy_35" : RegionName)),
   (("candidate_vto_copy_35" : RegionName), ("candidate_vto_copy_36" : RegionName)),
   (("candidate_vto_copy_36" : RegionName), ("candidate_vto_copy_37" : RegionName)),
   (("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_20" : RegionName)),
   (("candidate_vto_copy_5" : RegionName), ("candidate_vto_copy_18" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_6", "candidate_vadd_7", "candidate_vadd_8", "candidate_vadd_9", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vbmm_4", "candidate_vbmm_5", "candidate_vbmm_6", "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_6", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vgt", "candidate_vgt_1", "candidate_vgt_2", "candidate_vlogsumexp", "candidate_vlogsumexp_1", "candidate_vlogsumexp_2", "candidate_vmasked_fill", "candidate_vmasked_fill_1", "candidate_vmasked_fill_2", "candidate_vmm_1", "candidate_vmm_10", "candidate_vmm_3", "candidate_vmm_4", "candidate_vmm_5", "candidate_vmm_6", "candidate_vmm_7", "candidate_vmm_8", "candidate_vmul_21", "candidate_vmul_22", "candidate_vmul_23", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsoftmax_2", "candidate_vsub_6", "candidate_vsub_7", "candidate_vsub_8", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_28", "candidate_vto_copy_29", "candidate_vto_copy_30", "candidate_vto_copy_31", "candidate_vto_copy_32", "candidate_vto_copy_33", "candidate_vto_copy_34", "candidate_vto_copy_35", "candidate_vto_copy_36", "candidate_vto_copy_5", "candidate_vto_copy_6", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_reuse_varlen_wgrad.ReusedForwardSource
