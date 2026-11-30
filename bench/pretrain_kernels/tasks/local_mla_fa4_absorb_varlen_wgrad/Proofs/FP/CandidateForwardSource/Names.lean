import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForwardSource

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
  []

private def regions : List (RegionName × RegionName) :=
  [(("candidate_vto_copy_18" : RegionName), ("candidate_vto_copy_19" : RegionName)),
   (("candidate_vto_copy_19" : RegionName), ("candidate_vto_copy_5" : RegionName)),
   (("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_21" : RegionName)),
   (("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_22" : RegionName)),
   (("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_20" : RegionName)),
   (("candidate_vto_copy_37" : RegionName), ("candidate_vto_copy_38" : RegionName)),
   (("candidate_vto_copy_38" : RegionName), ("candidate_vto_copy_39" : RegionName)),
   (("candidate_vto_copy_39" : RegionName), ("candidate_vto_copy_40" : RegionName)),
   (("candidate_vto_copy_40" : RegionName), ("candidate_vto_copy_41" : RegionName)),
   (("candidate_vto_copy_41" : RegionName), ("candidate_vto_copy_42" : RegionName)),
   (("candidate_vto_copy_42" : RegionName), ("candidate_vto_copy_43" : RegionName)),
   (("candidate_vto_copy_43" : RegionName), ("candidate_vto_copy_44" : RegionName)),
   (("candidate_vto_copy_44" : RegionName), ("candidate_vto_copy_45" : RegionName)),
   (("candidate_vto_copy_45" : RegionName), ("candidate_vto_copy_46" : RegionName)),
   (("candidate_vto_copy_46" : RegionName), ("candidate_vto_copy_37" : RegionName)),
   (("candidate_vto_copy_5" : RegionName), ("candidate_vto_copy_18" : RegionName))]

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private def ports : List RegionName :=
  ["candidate_vadd_12", "candidate_vadd_13", "candidate_vadd_14", "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_12", "candidate_vbmm_5", "candidate_vbmm_6", "candidate_vbmm_7", "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_10", "candidate_vcat_4", "candidate_vcat_5", "candidate_vcat_7", "candidate_vcat_8", "candidate_vcat_9", "candidate_vgt_3", "candidate_vgt_4", "candidate_vgt_5", "candidate_vlogsumexp_3", "candidate_vlogsumexp_4", "candidate_vlogsumexp_5", "candidate_vmasked_fill_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_1", "candidate_vmm_10", "candidate_vmul_24", "candidate_vmul_25", "candidate_vmul_26", "candidate_vsoftmax_3", "candidate_vsoftmax_4", "candidate_vsoftmax_5", "candidate_vsub_10", "candidate_vsub_11", "candidate_vsub_9", "candidate_vto_copy_21", "candidate_vto_copy_37", "candidate_vto_copy_38", "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42", "candidate_vto_copy_43", "candidate_vto_copy_44", "candidate_vto_copy_45", "candidate_vto_copy_5", "candidate_vto_copy_6", "input1"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.CandidateForwardSource
