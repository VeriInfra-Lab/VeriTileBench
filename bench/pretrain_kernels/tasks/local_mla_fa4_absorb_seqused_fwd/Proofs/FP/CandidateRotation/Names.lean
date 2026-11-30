import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateRotation

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r49_value", "r69_value"),
   ("r49_z", "r69_z"),
   ("r50_value", "r70_value"),
   ("r50_z", "r70_z"),
   ("r51_value", "r71_value"),
   ("r51_z", "r71_z"),
   ("r52_value", "r72_value"),
   ("r52_z", "r72_z"),
   ("r53_value", "r63_value"),
   ("r53_z", "r63_z"),
   ("r54_value", "r64_value"),
   ("r54_z", "r64_z"),
   ("r55_value", "r65_value"),
   ("r55_z", "r65_z"),
   ("r56_value", "r66_value"),
   ("r56_z", "r66_z"),
   ("r57_value", "r67_value"),
   ("r57_z", "r67_z"),
   ("r58_value", "r68_value"),
   ("r58_z", "r68_z"),
   ("r59_value", "r49_value"),
   ("r59_z", "r49_z"),
   ("r60_value", "r50_value"),
   ("r60_z", "r50_z"),
   ("r61_value", "r51_value"),
   ("r61_z", "r51_z"),
   ("r62_value", "r52_value"),
   ("r62_z", "r52_z"),
   ("r63_value", "r53_value"),
   ("r63_z", "r53_z"),
   ("r64_value", "r54_value"),
   ("r64_z", "r54_z"),
   ("r65_value", "r55_value"),
   ("r65_z", "r55_z"),
   ("r66_value", "r56_value"),
   ("r66_z", "r56_z"),
   ("r67_value", "r57_value"),
   ("r67_z", "r57_z"),
   ("r68_value", "r58_value"),
   ("r68_z", "r58_z"),
   ("r69_value", "r59_value"),
   ("r69_z", "r59_z"),
   ("r70_value", "r60_value"),
   ("r70_z", "r60_z"),
   ("r71_value", "r61_value"),
   ("r71_z", "r61_z"),
   ("r72_value", "r62_value"),
   ("r72_z", "r62_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_4", "vadd_4"),
   ("candidate_vadd_5", "vadd_5"),
   ("candidate_vcat_5", "vcat_5"),
   ("candidate_vcat_6", "vcat_6"),
   ("candidate_vmm_1", "vmm_1"),
   ("candidate_vmm_2", "vmm_2"),
   ("candidate_vmul_13", "vmul_13"),
   ("candidate_vmul_14", "vmul_14"),
   ("candidate_vmul_15", "vmul_15"),
   ("candidate_vmul_16", "vmul_16"),
   ("candidate_vmul_17", "vmul_17"),
   ("candidate_vmul_18", "vmul_18"),
   ("candidate_vmul_19", "vmul_19"),
   ("candidate_vmul_20", "vmul_20"),
   ("candidate_vsub_13", "vsub_13"),
   ("candidate_vsub_14", "vsub_14"),
   ("candidate_vto_copy_14", "vto_copy_14"),
   ("candidate_vto_copy_15", "vto_copy_15"),
   ("vadd_4", "candidate_vadd_4"),
   ("vadd_5", "candidate_vadd_5"),
   ("vcat_5", "candidate_vcat_5"),
   ("vcat_6", "candidate_vcat_6"),
   ("vmm_1", "candidate_vmm_1"),
   ("vmm_2", "candidate_vmm_2"),
   ("vmul_13", "candidate_vmul_13"),
   ("vmul_14", "candidate_vmul_14"),
   ("vmul_15", "candidate_vmul_15"),
   ("vmul_16", "candidate_vmul_16"),
   ("vmul_17", "candidate_vmul_17"),
   ("vmul_18", "candidate_vmul_18"),
   ("vmul_19", "candidate_vmul_19"),
   ("vmul_20", "candidate_vmul_20"),
   ("vsub_13", "candidate_vsub_13"),
   ("vsub_14", "candidate_vsub_14"),
   ("vto_copy_14", "candidate_vto_copy_14"),
   ("vto_copy_15", "candidate_vto_copy_15")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_seqused_fwd.Kernels.original.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["vadd_4", "vadd_5", "vcat_5", "vcat_6",
   "vmm_1", "vmm_2", "vmul_13", "vmul_14",
   "vmul_15", "vmul_16", "vmul_17", "vmul_18",
   "vmul_19", "vmul_20", "vsub_13", "vsub_14",
   "vto_copy_14", "vto_copy_15"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.CandidateRotation
