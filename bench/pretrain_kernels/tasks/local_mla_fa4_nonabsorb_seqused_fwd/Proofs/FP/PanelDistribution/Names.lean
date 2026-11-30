import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelDistribution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 7200000

private def registers : List (RegName × RegName) :=
  [("r167_value", "r180_value"),
   ("r167_z", "r180_z"),
   ("r168_value", "r181_value"),
   ("r168_z", "r181_z"),
   ("r169_value", "r182_value"),
   ("r169_z", "r182_z"),
   ("r170_value", "r183_value"),
   ("r170_z", "r183_z"),
   ("r171_value", "r184_value"),
   ("r171_z", "r184_z"),
   ("r172_lane", "r185_lane"),
   ("r172_maximum", "r185_maximum"),
   ("r172_row_values", "r185_row_values"),
   ("r172_total", "r185_total"),
   ("r172_value", "r185_value"),
   ("r172_weights", "r185_weights"),
   ("r172_z", "r185_z"),
   ("r173_value", "r186_value"),
   ("r173_z", "r186_z"),
   ("r180_value", "r167_value"),
   ("r180_z", "r167_z"),
   ("r181_value", "r168_value"),
   ("r181_z", "r168_z"),
   ("r182_value", "r169_value"),
   ("r182_z", "r169_z"),
   ("r183_value", "r170_value"),
   ("r183_z", "r170_z"),
   ("r184_value", "r171_value"),
   ("r184_z", "r171_z"),
   ("r185_lane", "r172_lane"),
   ("r185_maximum", "r172_maximum"),
   ("r185_row_values", "r172_row_values"),
   ("r185_total", "r172_total"),
   ("r185_value", "r172_value"),
   ("r185_weights", "r172_weights"),
   ("r185_z", "r172_z"),
   ("r186_value", "r173_value"),
   ("r186_z", "r173_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vadd_12", "candidate_vadd_19"),
   ("candidate_vadd_18", "candidate_vbmm_26"),
   ("candidate_vadd_19", "candidate_vadd_12"),
   ("candidate_vbmm_26", "candidate_vadd_18"),
   ("candidate_vto_copy_42", "candidate_vto_copy_56"),
   ("candidate_vto_copy_56", "candidate_vto_copy_42")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map (fun pair => (⟨pair.1⟩, ⟨pair.2⟩))

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev donorBody := local_mla_fa4_absorb_seqused_fwd.Kernels.candidate.surfaceBody
abbrev targetBody := Kernels.candidate.surfaceBody
abbrev former := local_mla_fa4_absorb_seqused_fwd.BufferBounds.bounds
abbrev limits := BufferBounds.bounds
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

private def ports : List RegionName :=
  ["candidate_vadd_18", "candidate_vadd_19", "candidate_vgt_6", "candidate_vmasked_fill_6",
   "candidate_vmul_27", "candidate_vsoftmax_6", "candidate_vsub_21", "candidate_vto_copy_56"]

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
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelDistribution
