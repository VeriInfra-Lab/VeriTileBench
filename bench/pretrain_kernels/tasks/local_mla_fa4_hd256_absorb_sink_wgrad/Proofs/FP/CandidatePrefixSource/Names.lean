import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000
attribute [local irreducible] Transfers

abbrev reference := Kernels.original.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def registerSwaps : List (RegName × RegName) :=
  [("r19_value", "r17_value"),
   ("r19_z", "r17_z")]

private def regionSwaps : List (RegionName × RegionName) :=
  [("vadd", "candidate_vadd"),
   ("vadd_1", "candidate_vadd_1"),
   ("vmul", "candidate_vmul"),
   ("vmul_1", "candidate_vmul_1"),
   ("vmul_2", "candidate_vmul_2"),
   ("vmul_3", "candidate_vmul_3"),
   ("vmul_4", "candidate_vmul_4"),
   ("vmul_5", "candidate_vmul_5"),
   ("vmul_6", "candidate_vmul_6"),
   ("vmul_7", "candidate_vmul_7"),
   ("vto_copy", "candidate_vto_copy"),
   ("vto_copy_1", "candidate_vto_copy_1"),
   ("vto_copy_14", "candidate_vto_copy_14"),
   ("vto_copy_18", "candidate_vto_copy_18"),
   ("vto_copy_2", "candidate_vto_copy_2"),
   ("vto_copy_3", "candidate_vto_copy_3"),
   ("vto_copy_4", "candidate_vto_copy_4"),
   ("vto_copy_6", "candidate_vto_copy_6")]

def names : Renaming :=
  ⟨registerSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _),
    regionSwaps.foldl (fun f p => f.trans (Equiv.swap p.1 p.2)) (Equiv.refl _)⟩

private def ports : List RegionName :=
  ["parameter0", "parameter1", "parameter2", "parameter3",
   "parameter4", "parameter5", "parameter6", "parameter7",
   "vadd", "vadd_1", "vmul", "vmul_1",
   "vmul_2", "vmul_3", "vmul_4", "vmul_5",
   "vmul_6", "vmul_7", "vto_copy", "vto_copy_1",
   "vto_copy_14", "vto_copy_18", "vto_copy_2", "vto_copy_3",
   "vto_copy_4", "vto_copy_6"]

theorem capacity (r : RegionName) (present : r ∈ ports) :
    limits r = sourceBounds names limits r := by
  have checked : ports.all (fun r => decide (limits r = sourceBounds names limits r)) = Bool.true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r present)

#axiomsClean capacity

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.CandidatePrefixSource
