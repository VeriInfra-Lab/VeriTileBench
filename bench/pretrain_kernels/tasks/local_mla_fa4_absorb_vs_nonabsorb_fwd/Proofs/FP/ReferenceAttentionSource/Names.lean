import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceAttentionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.original.surfaceBody
abbrev former := VeriTile.Triton.FP.NonAbsorbWideScore.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  []

private def regionCycles : List (List RegionName) :=
  [[("candidate_vadd_6" : RegionName), ("vadd_6" : RegionName)],
   [("candidate_vadd_7" : RegionName), ("vadd_7" : RegionName)],
   [("candidate_vbmm" : RegionName), ("vbmm" : RegionName)],
   [("candidate_vbmm_1" : RegionName), ("vbmm_1" : RegionName)],
   [("candidate_vbmm_2" : RegionName), ("vbmm_2" : RegionName)],
   [("candidate_vbmm_3" : RegionName), ("vbmm_3" : RegionName)],
   [("candidate_vbmm_4" : RegionName), ("vbmm_4" : RegionName)],
   [("candidate_vbmm_5" : RegionName), ("vbmm_5" : RegionName)],
   [("candidate_vcat" : RegionName), ("vcat" : RegionName)],
   [("candidate_vcat_1" : RegionName), ("vcat_1" : RegionName)],
   [("candidate_vcat_2" : RegionName), ("vcat_2" : RegionName)],
   [("candidate_vcat_3" : RegionName), ("vcat_3" : RegionName)],
   [("candidate_vcat_4" : RegionName), ("vcat_4" : RegionName)],
   [("candidate_vgt" : RegionName), ("vgt" : RegionName)],
   [("candidate_vgt_1" : RegionName), ("vgt_1" : RegionName)],
   [("candidate_vmasked_fill_2" : RegionName), ("vmasked_fill_2" : RegionName)],
   [("candidate_vmasked_fill_3" : RegionName), ("vmasked_fill_3" : RegionName)],
   [("candidate_vmm_1" : RegionName), ("vmm_1" : RegionName)],
   [("candidate_vmm_3" : RegionName), ("vmm_3" : RegionName)],
   [("candidate_vmul_19" : RegionName), ("vmul_19" : RegionName)],
   [("candidate_vmul_20" : RegionName), ("vmul_20" : RegionName)],
   [("candidate_vsoftmax" : RegionName), ("vsoftmax" : RegionName)],
   [("candidate_vsoftmax_1" : RegionName), ("vsoftmax_1" : RegionName)],
   [("candidate_vsub_2" : RegionName), ("vsub_2" : RegionName)],
   [("candidate_vsub_3" : RegionName), ("vsub_3" : RegionName)],
   [("candidate_vto_copy_20" : RegionName), ("vto_copy_20" : RegionName)],
   [("candidate_vto_copy_21" : RegionName), ("vto_copy_21" : RegionName)],
   [("candidate_vto_copy_22" : RegionName), ("vto_copy_22" : RegionName)],
   [("candidate_vto_copy_23" : RegionName), ("vto_copy_23" : RegionName)],
   [("candidate_vto_copy_24" : RegionName), ("vto_copy_24" : RegionName)],
   [("candidate_vto_copy_25" : RegionName), ("vto_copy_25" : RegionName)],
   [("candidate_vto_copy_6" : RegionName), ("vto_copy_6" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_6", "candidate_vadd_7", "candidate_vbmm", "candidate_vbmm_1", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vbmm_4", "candidate_vbmm_5", "candidate_vcat", "candidate_vcat_1", "candidate_vcat_2", "candidate_vcat_3"]

private def ports1 : List RegionName :=
  ["candidate_vcat_4", "candidate_vgt", "candidate_vgt_1", "candidate_vmasked_fill_2", "candidate_vmasked_fill_3", "candidate_vmm_1", "candidate_vmm_3", "candidate_vmul_19", "candidate_vmul_20", "candidate_vsoftmax", "candidate_vsoftmax_1", "candidate_vsub_2"]

private def ports2 : List RegionName :=
  ["candidate_vsub_3", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_6", "out"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_fwd.ReferenceAttentionSource
