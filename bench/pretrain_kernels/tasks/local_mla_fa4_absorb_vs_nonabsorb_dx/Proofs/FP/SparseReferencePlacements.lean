import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseReferenceDerivatives
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterValueLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.NarrowKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterKeyLater
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.NarrowKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.ScatterKeyEarlier
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_wgrad.Proofs.FP.SparseReferencePlacement.AddKey

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferencePlacements

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.AbsorbCandidateBounds (Transfers trace)
open local_mla_fa4_hd256_absorb_wgrad.RenamingTable (equivalence)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] Transfers relabel

private abbrev former := ReferenceSparseForwardSource.former
private abbrev limits := BufferBounds.bounds
private abbrev source (i : Nat) := (ReferenceSparseForwardSource.donor.drop i).take 5
private abbrev target (i : Nat) := (Kernels.original.surfaceBody.drop i).take 5

private theorem capacity {names : Renaming} (ports : List RegionName)
    (checked : ports.all (fun p => decide (former p = sourceBounds names limits p)) = Bool.true)
    (r : RegionName) (used : r ∈ ports) : former r = sourceBounds names limits r :=
  of_decide_eq_true (List.all_eq_true.mp checked r used)

namespace At427

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r81_z","r82_z"), ("r81_value","r82_value"), ("r82_z","r81_z"), ("r82_value","r81_value")]
  let regions : List (RegionName × RegionName) := []
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 423) (target 427) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 423) := by
  have valid := capacity (names := names) ["vbmm_6", "vslice_backward"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vbmm_6" 131072 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (target 427) s t ∧
      MemoryAs t "vslice_backward" 262144 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterValueLater.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At427

namespace At432

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r82_z","r83_z"), ("r82_value","r83_value"), ("r83_z","r82_z"), ("r83_value","r82_value")]
  let regions : List (RegionName × RegionName) := [("vto_copy_28","vto_copy_27"), ("vto_copy_27","vto_copy_28")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 428) (target 432) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 428) := by
  have valid := capacity (names := names) ["vbmm_8", "vto_copy_28"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vbmm_8" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (model rest) limits (target 432) s t ∧
      MemoryAs t "vto_copy_27" 196608 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.NarrowKeyLater.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At432

namespace At437

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r83_z","r84_z"), ("r83_value","r84_value"), ("r84_z","r83_z"), ("r84_value","r83_value")]
  let regions : List (RegionName × RegionName) := [("vto_copy_28","vto_copy_27"), ("vto_copy_27","vto_copy_28")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 433) (target 437) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 433) := by
  have valid := capacity (names := names) ["vto_copy_28", "vslice_backward_1"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vto_copy_27" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (target 437) s t ∧
      MemoryAs t "vslice_backward_1" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterKeyLater.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At437

namespace At447

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r83_z","r86_z"), ("r83_value","r86_value"), ("r86_z","r83_z"), ("r86_value","r83_value")]
  let regions : List (RegionName × RegionName) := [("vslice_backward_1","vslice_backward_2"), ("vslice_backward_2","vslice_backward_1")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 433) (target 447) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 433) := by
  have valid := capacity (names := names) ["vto_copy_28", "vslice_backward_1"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vto_copy_28" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (target 447) s t ∧
      MemoryAs t "vslice_backward_2" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterKeyLater.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At447

namespace At503

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r93_z","r97_z"), ("r93_value","r97_value"), ("r97_z","r93_z"), ("r97_value","r93_value")]
  let regions : List (RegionName × RegionName) := [("vbmm_11","vbmm_12"), ("vbmm_12","vbmm_11")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 485) (target 503) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 485) := by
  have valid := capacity (names := names) ["vbmm_11", "vto_copy_30"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vbmm_12" 196608 (fun _ => fp zero32)) :
    ∃ t, Trace (model rest) limits (target 503) s t ∧
      MemoryAs t "vto_copy_30" 196608 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.NarrowKeyEarlier.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At503

namespace At508

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r94_z","r98_z"), ("r94_value","r98_value"), ("r98_z","r94_z"), ("r98_value","r94_value")]
  let regions : List (RegionName × RegionName) := [("vslice_backward_3","vslice_backward_4"), ("vslice_backward_4","vslice_backward_3")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 490) (target 508) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 490) := by
  have valid := capacity (names := names) ["vto_copy_30", "vslice_backward_3"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vto_copy_30" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (target 508) s t ∧
      MemoryAs t "vslice_backward_4" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterKeyEarlier.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At508

namespace At513

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r95_z","r99_z"), ("r95_value","r99_value"), ("r99_z","r95_z"), ("r99_value","r95_value")]
  let regions : List (RegionName × RegionName) := [("vslice_backward_3","vslice_backward_4"), ("vslice_backward_4","vslice_backward_3")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 495) (target 513) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 495) := by
  have valid := capacity (names := names) ["vslice_backward_1", "vslice_backward_3", "vadd_9"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vslice_backward_1" 393216 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_4" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (model (withBf16Add rest)) limits (target 513) s t ∧
      MemoryAs t "vadd_9" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.AddKey.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
    (source_memory (names := names) (by decide +kernel) input1)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At513

namespace At523

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r94_z","r101_z"), ("r94_value","r101_value"), ("r101_z","r94_z"), ("r101_value","r94_value")]
  let regions : List (RegionName × RegionName) := [("vto_copy_30","vto_copy_31"), ("vslice_backward_3","vslice_backward_5"), ("vto_copy_31","vto_copy_30"), ("vslice_backward_5","vslice_backward_3")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 490) (target 523) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 490) := by
  have valid := capacity (names := names) ["vto_copy_30", "vslice_backward_3"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vto_copy_31" 196608 (fun _ => bf plus16)) :
    ∃ t, Trace (model rest) limits (target 523) s t ∧
      MemoryAs t "vslice_backward_5" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.ScatterKeyEarlier.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At523

namespace At528

private def names : Renaming :=
  let regs : List (RegName × RegName) := [("r95_z","r102_z"), ("r95_value","r102_value"), ("r102_z","r95_z"), ("r102_value","r95_value")]
  let regions : List (RegionName × RegionName) := [("vslice_backward_1","vslice_backward_2"), ("vslice_backward_3","vslice_backward_5"), ("vadd_9","vadd_10"), ("vslice_backward_2","vslice_backward_1"), ("vslice_backward_5","vslice_backward_3"), ("vadd_10","vadd_9")]
  ⟨equivalence regs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    equivalence regions (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem binding : ProgramCorrespondence names (source 495) (target 528) := by
  prove_gradient_correspondence

private theorem bounds (M : Algebra Word) : Transfers M former (sourceBounds names limits) (source 495) := by
  have valid := capacity (names := names) ["vslice_backward_1", "vslice_backward_3", "vadd_9"] (by decide +kernel)
  prove_bound_transfer valid

theorem execute (rest : Algebra Word) (s : State Word)
    (input0 : MemoryAs s "vslice_backward_2" 393216 (fun _ => bf plus16))
    (input1 : MemoryAs s "vslice_backward_5" 393216 (fun _ => bf plus16)) :
    ∃ t, Trace (model (withBf16Add rest)) limits (target 528) s t ∧
      MemoryAs t "vadd_10" 393216 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  obtain ⟨t, ran, result⟩ := local_mla_fa4_absorb_vs_nonabsorb_wgrad.SparseReferencePlacement.AddKey.execute rest seed
    (source_memory (names := names) (by decide +kernel) input0)
    (source_memory (names := names) (by decide +kernel) input1)
  exact ⟨relabel names t, binding.transfer_trace _ limits s t ran.ran (trace _ former _ _ (bounds _) _ ran.safe),
    target_memory (names := names) (by decide +kernel) result⟩

#axiomsClean execute
end At528

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseReferencePlacements
