import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateForwardSource

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option linter.unnecessarySimpa false
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) := []

private def regionStrings : List (String × String) :=
  [("candidate_vto_copy_20", "candidate_vto_copy_5"),
   ("candidate_vto_copy_23", "candidate_vto_copy_24"),
   ("candidate_vto_copy_24", "candidate_vto_copy_25"),
   ("candidate_vto_copy_25", "candidate_vto_copy_26"),
   ("candidate_vto_copy_26", "candidate_vto_copy_27"),
   ("candidate_vto_copy_27", "candidate_vto_copy_28"),
   ("candidate_vto_copy_28", "candidate_vto_copy_23"),
   ("candidate_vto_copy_38", "candidate_vto_copy_39"),
   ("candidate_vto_copy_39", "candidate_vto_copy_40"),
   ("candidate_vto_copy_40", "candidate_vto_copy_41"),
   ("candidate_vto_copy_41", "candidate_vto_copy_42"),
   ("candidate_vto_copy_42", "candidate_vto_copy_43"),
   ("candidate_vto_copy_43", "candidate_vto_copy_44"),
   ("candidate_vto_copy_44", "candidate_vto_copy_38"),
   ("candidate_vto_copy_5", "candidate_vto_copy_20")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_te_rope_absorb_dx.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_te_rope_absorb_dx.WitnessInput.bounds
abbrev limits := WitnessInput.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_10", "candidate_vadd_11", "candidate_vadd_4", "candidate_vadd_5",
   "candidate_vbmm_10", "candidate_vbmm_11", "candidate_vbmm_6", "candidate_vbmm_7",
   "candidate_vbmm_8", "candidate_vbmm_9", "candidate_vcat_3", "candidate_vcat_4",
   "candidate_vcat_5", "candidate_vcat_6", "candidate_vcos_2", "candidate_vcos_3",
   "candidate_vdiv_2", "candidate_vgt_2", "candidate_vgt_3", "candidate_vlogsumexp_2",
   "candidate_vlogsumexp_3", "candidate_vmasked_fill_4", "candidate_vmasked_fill_5", "candidate_vmm_1",
   "candidate_vmm_2", "candidate_vmm_8", "candidate_vmul_17", "candidate_vmul_18",
   "candidate_vmul_19", "candidate_vmul_20", "candidate_vmul_21", "candidate_vmul_22",
   "candidate_vmul_25", "candidate_vmul_26", "candidate_vneg", "candidate_vneg_1",
   "candidate_vpow_5", "candidate_vreciprocal_2", "candidate_vsin_2", "candidate_vsin_3",
   "candidate_vsoftmax_2", "candidate_vsoftmax_3", "candidate_vstack", "candidate_vstack_1",
   "candidate_vsub_2", "candidate_vsub_3", "candidate_vto_copy_23", "candidate_vto_copy_24",
   "candidate_vto_copy_25", "candidate_vto_copy_26", "candidate_vto_copy_27", "candidate_vto_copy_38",
   "candidate_vto_copy_39", "candidate_vto_copy_40", "candidate_vto_copy_41", "candidate_vto_copy_42",
   "candidate_vto_copy_43", "candidate_vto_copy_5", "candidate_vto_copy_6", "input1"]

private theorem capacities :
    ports.all (fun r => decide (former r = sourceBounds names limits r)) = Bool.true := by
  decide +kernel

theorem capacity (r : RegionName) (seen : r ∈ ports) :
    former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp capacities r seen)

theorem join {a b c d : List ComputeStmt}
    (first : ProgramCorrespondence names a b) (last : ProgramCorrespondence names c d) :
    ProgramCorrespondence names (a ++ c) (b ++ d) := by
  induction first with
  | empty => exact last
  | cons h _ ih => exact .cons h ih

attribute [local irreducible] relabel in
theorem transfer (M : Algebra Word) (a b : List ComputeStmt) (s t : State Word)
    (binding : ProgramCorrespondence names a b)
    (caps : Transfers M former (sourceBounds names limits) a)
    (old : Trace M former a (relabel names.symm s) t) :
    Trace M limits b s (relabel names t) :=
  binding.transfer_trace M limits s t old.ran
    (trace M former (sourceBounds names limits) a caps _ old.safe)

#axiomsClean transfer
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_wgrad.CandidateForwardSource
