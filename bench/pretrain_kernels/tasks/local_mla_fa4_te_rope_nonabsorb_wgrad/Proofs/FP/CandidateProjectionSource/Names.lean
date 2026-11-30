import Mathlib.GroupTheory.Perm.List
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateProjectionSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers append trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 15500000
attribute [local irreducible] Transfers

abbrev donor := local_mla_fa4_te_rope_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerCycles : List (List RegName) :=
  []

private def regionCycles : List (List RegionName) :=
  [[("candidate_vto_copy_20" : RegionName), ("candidate_vto_copy_21" : RegionName), ("candidate_vto_copy_22" : RegionName), ("candidate_vto_copy_23" : RegionName), ("candidate_vto_copy_24" : RegionName), ("candidate_vto_copy_25" : RegionName), ("candidate_vto_copy_26" : RegionName), ("candidate_vto_copy_27" : RegionName), ("candidate_vto_copy_28" : RegionName), ("candidate_vto_copy_5" : RegionName)]]

private def permutation {α : Type} [DecidableEq α] (cycles : List (List α)) : Equiv.Perm α :=
  cycles.foldl (fun acc cycle => acc.trans cycle.formPerm) (Equiv.refl α)

def names : Renaming := ⟨permutation registerCycles, permutation regionCycles⟩

private def ports0 : List RegionName :=
  ["candidate_vadd_2", "candidate_vadd_3", "candidate_vadd_4", "candidate_vadd_5", "candidate_vbmm_2", "candidate_vbmm_3", "candidate_vcat_2", "candidate_vcat_3", "candidate_vcos_2", "candidate_vcos_3", "candidate_vdiv_2", "candidate_vmean"]

private def ports1 : List RegionName :=
  ["candidate_vmean_1", "candidate_vmm", "candidate_vmm_1", "candidate_vmm_2", "candidate_vmul_13", "candidate_vmul_14", "candidate_vmul_15", "candidate_vmul_16", "candidate_vmul_17", "candidate_vmul_18", "candidate_vmul_19", "candidate_vmul_20"]

private def ports2 : List RegionName :=
  ["candidate_vmul_21", "candidate_vmul_22", "candidate_vneg", "candidate_vneg_1", "candidate_vpow_3", "candidate_vpow_4", "candidate_vpow_5", "candidate_vreciprocal_2", "candidate_vrsqrt", "candidate_vrsqrt_1", "candidate_vsin_2", "candidate_vsin_3"]

private def ports3 : List RegionName :=
  ["candidate_vstack", "candidate_vstack_1", "candidate_vto_copy", "candidate_vto_copy_1", "candidate_vto_copy_2", "candidate_vto_copy_20", "candidate_vto_copy_21", "candidate_vto_copy_22", "candidate_vto_copy_23", "candidate_vto_copy_24", "candidate_vto_copy_25", "candidate_vto_copy_26"]

private def ports4 : List RegionName :=
  ["candidate_vto_copy_27", "candidate_vto_copy_3", "candidate_vto_copy_4", "candidate_vto_copy_5", "input0"]

private def ports : List RegionName :=
  ports0 ++ ports1 ++ ports2 ++ ports3 ++ ports4

private def sameCapacity (r : RegionName) : Bool := decide (former r = sourceBounds names limits r)

private theorem cap0 : ports0.all sameCapacity = Bool.true := by decide +kernel

private theorem cap1 : ports1.all sameCapacity = Bool.true := by decide +kernel

private theorem cap2 : ports2.all sameCapacity = Bool.true := by decide +kernel

private theorem cap3 : ports3.all sameCapacity = Bool.true := by decide +kernel

private theorem cap4 : ports4.all sameCapacity = Bool.true := by decide +kernel

theorem capacity (r : RegionName) (used : r ∈ ports) :
    former r = sourceBounds names limits r := by
  have checked : ports.all sameCapacity = Bool.true := by
    simp only [ports, List.all_append, cap0, cap1, cap2, cap3, cap4, Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp checked r used)

theorem join {a b c d : List ComputeStmt} (head : ProgramCorrespondence names a b)
    (tail : ProgramCorrespondence names c d) : ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction head with
  | empty => exact tail
  | cons stmt _ ih => exact .cons stmt ih

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.CandidateProjectionSource
