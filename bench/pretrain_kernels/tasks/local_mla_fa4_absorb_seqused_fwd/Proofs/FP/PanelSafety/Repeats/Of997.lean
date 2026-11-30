import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PanelSafety.Matrix.At997
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.PositionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_fwd.Proofs.FP.BoundTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of997
open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open BufferBounds (bounds)
private abbrev body := Kernels.candidate.surfaceBody
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

namespace At421
private def regs : List (RegName × RegName) := [("r189_col", "r81_col"), ("r189_group", "r81_group"), ("r189_lane", "r81_lane"), ("r189_left", "r81_left"), ("r189_right", "r81_right"), ("r189_row", "r81_row"), ("r189_value", "r81_value"), ("r81_col", "r189_col"), ("r81_group", "r189_group"), ("r81_lane", "r189_lane"), ("r81_left", "r189_left"), ("r81_right", "r189_right"), ("r81_row", "r189_row"), ("r81_value", "r189_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_2", "candidate_vbmm_20"), ("candidate_vbmm_20", "candidate_vbmm_2"), ("candidate_vcat_14", "candidate_vcat_8"), ("candidate_vcat_8", "candidate_vcat_14")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 421 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 421 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At421

namespace At517
private def regs : List (RegName × RegName) := [("r189_col", "r99_col"), ("r189_group", "r99_group"), ("r189_lane", "r99_lane"), ("r189_left", "r99_left"), ("r189_right", "r99_right"), ("r189_row", "r99_row"), ("r189_value", "r99_value"), ("r99_col", "r189_col"), ("r99_group", "r189_group"), ("r99_lane", "r189_lane"), ("r99_left", "r189_left"), ("r99_right", "r189_right"), ("r99_row", "r189_row"), ("r99_value", "r189_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_20", "candidate_vbmm_5"), ("candidate_vbmm_5", "candidate_vbmm_20"), ("candidate_vcat_14", "candidate_vcat_9"), ("candidate_vcat_9", "candidate_vcat_14")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 517 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 517 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At517

namespace At613
private def regs : List (RegName × RegName) := [("r117_col", "r189_col"), ("r117_group", "r189_group"), ("r117_lane", "r189_lane"), ("r117_left", "r189_left"), ("r117_right", "r189_right"), ("r117_row", "r189_row"), ("r117_value", "r189_value"), ("r189_col", "r117_col"), ("r189_group", "r117_group"), ("r189_lane", "r117_lane"), ("r189_left", "r117_left"), ("r189_right", "r117_right"), ("r189_row", "r117_row"), ("r189_value", "r117_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_20", "candidate_vbmm_8"), ("candidate_vbmm_8", "candidate_vbmm_20"), ("candidate_vcat_10", "candidate_vcat_14"), ("candidate_vcat_14", "candidate_vcat_10")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 613 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 613 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At613

namespace At709
private def regs : List (RegName × RegName) := [("r135_col", "r189_col"), ("r135_group", "r189_group"), ("r135_lane", "r189_lane"), ("r135_left", "r189_left"), ("r135_right", "r189_right"), ("r135_row", "r189_row"), ("r135_value", "r189_value"), ("r189_col", "r135_col"), ("r189_group", "r135_group"), ("r189_lane", "r135_lane"), ("r189_left", "r135_left"), ("r189_right", "r135_right"), ("r189_row", "r135_row"), ("r189_value", "r135_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_11", "candidate_vbmm_20"), ("candidate_vbmm_20", "candidate_vbmm_11"), ("candidate_vcat_11", "candidate_vcat_14"), ("candidate_vcat_14", "candidate_vcat_11")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 709 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 709 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At709

namespace At805
private def regs : List (RegName × RegName) := [("r153_col", "r189_col"), ("r153_group", "r189_group"), ("r153_lane", "r189_lane"), ("r153_left", "r189_left"), ("r153_right", "r189_right"), ("r153_row", "r189_row"), ("r153_value", "r189_value"), ("r189_col", "r153_col"), ("r189_group", "r153_group"), ("r189_lane", "r153_lane"), ("r189_left", "r153_left"), ("r189_right", "r153_right"), ("r189_row", "r153_row"), ("r189_value", "r153_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_14", "candidate_vbmm_20"), ("candidate_vbmm_20", "candidate_vbmm_14"), ("candidate_vcat_12", "candidate_vcat_14"), ("candidate_vcat_14", "candidate_vcat_12")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 805 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 805 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At805

namespace At901
private def regs : List (RegName × RegName) := [("r171_col", "r189_col"), ("r171_group", "r189_group"), ("r171_lane", "r189_lane"), ("r171_left", "r189_left"), ("r171_right", "r189_right"), ("r171_row", "r189_row"), ("r171_value", "r189_value"), ("r189_col", "r171_col"), ("r189_group", "r171_group"), ("r189_lane", "r171_lane"), ("r189_left", "r171_left"), ("r189_right", "r171_right"), ("r189_row", "r171_row"), ("r189_value", "r171_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_17", "candidate_vbmm_20"), ("candidate_vbmm_20", "candidate_vbmm_17"), ("candidate_vcat_13", "candidate_vcat_14"), ("candidate_vcat_14", "candidate_vcat_13")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 901 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 901 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At901

namespace At1093
private def regs : List (RegName × RegName) := [("r189_col", "r207_col"), ("r189_group", "r207_group"), ("r189_lane", "r207_lane"), ("r189_left", "r207_left"), ("r189_right", "r207_right"), ("r189_row", "r207_row"), ("r189_value", "r207_value"), ("r207_col", "r189_col"), ("r207_group", "r189_group"), ("r207_lane", "r189_lane"), ("r207_left", "r189_left"), ("r207_right", "r189_right"), ("r207_row", "r189_row"), ("r207_value", "r189_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_20", "candidate_vbmm_23"), ("candidate_vbmm_23", "candidate_vbmm_20"), ("candidate_vcat_14", "candidate_vcat_15"), ("candidate_vcat_15", "candidate_vcat_14")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 1093 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1093 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1093

namespace At1189
private def regs : List (RegName × RegName) := [("r189_col", "r225_col"), ("r189_group", "r225_group"), ("r189_lane", "r225_lane"), ("r189_left", "r225_left"), ("r189_right", "r225_right"), ("r189_row", "r225_row"), ("r189_value", "r225_value"), ("r225_col", "r189_col"), ("r225_group", "r189_group"), ("r225_lane", "r189_lane"), ("r225_left", "r189_left"), ("r225_right", "r189_right"), ("r225_row", "r189_row"), ("r225_value", "r189_value")]
private def regions : List (RegionName × RegionName) := [("candidate_vbmm_20", "candidate_vbmm_26"), ("candidate_vbmm_26", "candidate_vbmm_20"), ("candidate_vcat_14", "candidate_vcat_16"), ("candidate_vcat_16", "candidate_vcat_14")]
private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
private def reads : List RegionName := ["candidate_vcat_14", "candidate_vto_copy_5", "candidate_vbmm_20"]
private theorem capacity (r : RegionName) (h : r ∈ reads) : bounds r = sourceBounds names bounds r := by
  have same : reads.all (fun z => decide (bounds z = sourceBounds names bounds z)) = Bool.true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp same r h)
private theorem binding : ProgramCorrespondence names (slice body 997 4) (slice body 1189 4) := by
  first | prove_reduction_correspondence | prove_position_correspondence
attribute [local irreducible] Transfers in
private theorem caps (M : Algebra Word) : Transfers M bounds (sourceBounds names bounds) (slice body 997 4) := by
  prove_bound_transfer capacity
theorem execute (M : Algebra Word) (s : State Word) : ∃ t, Trace (model M) bounds (slice body 1189 4) s t := by
  obtain ⟨u,run⟩ := PanelSafety.Matrix.At997.At997.execute M (relabel names.symm s)
  exact ⟨_, binding.transfer_trace (model M) bounds s u run.ran (trace _ _ _ _ (caps _) _ run.safe)⟩
#axiomsClean execute
end At1189
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Repeats.Of997
