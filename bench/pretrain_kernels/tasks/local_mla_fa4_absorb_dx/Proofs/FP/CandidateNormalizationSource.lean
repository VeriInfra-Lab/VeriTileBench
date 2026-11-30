import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateNormalizationSource

open VeriTile Triton FP.Structural RegisterRenaming

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private def registers : List (RegName × RegName) :=
  [("r61_lane", "r62_lane"),
   ("r61_maximum", "r62_maximum"),
   ("r61_row_values", "r62_row_values"),
   ("r61_total", "r62_total"),
   ("r61_value", "r62_value"),
   ("r61_weights", "r62_weights"),
   ("r61_z", "r62_z"),
   ("r62_lane", "r61_lane"),
   ("r62_maximum", "r61_maximum"),
   ("r62_row_values", "r61_row_values"),
   ("r62_total", "r61_total"),
   ("r62_value", "r63_value"),
   ("r62_weights", "r61_weights"),
   ("r62_z", "r63_z"),
   ("r63_value", "r61_value"),
   ("r63_z", "r61_z"),
   ("r72_lane", "r74_lane"),
   ("r72_maximum", "r74_maximum"),
   ("r72_row_values", "r74_row_values"),
   ("r72_total", "r74_total"),
   ("r72_value", "r74_value"),
   ("r72_weights", "r74_weights"),
   ("r72_z", "r74_z"),
   ("r73_value", "r75_value"),
   ("r73_z", "r75_z"),
   ("r74_lane", "r72_lane"),
   ("r74_maximum", "r72_maximum"),
   ("r74_row_values", "r72_row_values"),
   ("r74_total", "r72_total"),
   ("r74_value", "r72_value"),
   ("r74_weights", "r72_weights"),
   ("r74_z", "r72_z"),
   ("r75_value", "r73_value"),
   ("r75_z", "r73_z")]

private def regionStrings : List (String × String) :=
  [("candidate_vmasked_fill_2", "candidate_vmasked_fill_4"),
   ("candidate_vmasked_fill_3", "candidate_vmasked_fill_5"),
   ("candidate_vmasked_fill_4", "candidate_vmasked_fill_2"),
   ("candidate_vmasked_fill_5", "candidate_vmasked_fill_3"),
   ("candidate_vsoftmax", "candidate_vsoftmax_2"),
   ("candidate_vsoftmax_1", "candidate_vsoftmax_3"),
   ("candidate_vsoftmax_2", "candidate_vsoftmax"),
   ("candidate_vsoftmax_3", "candidate_vsoftmax_1"),
   ("candidate_vto_copy_22", "candidate_vto_copy_32"),
   ("candidate_vto_copy_25", "candidate_vto_copy_35"),
   ("candidate_vto_copy_32", "candidate_vto_copy_22"),
   ("candidate_vto_copy_35", "candidate_vto_copy_25")]

private def regions : List (RegionName × RegionName) :=
  regionStrings.map fun p => (⟨p.1⟩, ⟨p.2⟩)

def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

abbrev donor := local_mla_fa4_hd256_nonabsorb_fwd.Kernels.candidate.surfaceBody
abbrev target := Kernels.candidate.surfaceBody
abbrev slice (body : List ComputeStmt) (offset count : Nat) := (body.drop offset).take count

theorem first_probability :
    ProgramCorrespondence names (slice donor 310 11) (slice target 318 11) := by
  prove_reduction_correspondence

theorem first_cast :
    ProgramCorrespondence names (slice donor 321 5) (slice target 329 5) := by
  prove_reduction_correspondence

theorem second_probability :
    ProgramCorrespondence names (slice donor 366 11) (slice target 385 11) := by
  prove_reduction_correspondence

theorem second_cast :
    ProgramCorrespondence names (slice donor 377 5) (slice target 396 5) := by
  prove_reduction_correspondence

#axiomsClean first_probability
#axiomsClean first_cast
#axiomsClean second_probability
#axiomsClean second_cast
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.CandidateNormalizationSource
