import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_wgrad.Proofs.FP.ReferenceWeights
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Original15Words
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceWeightCasts

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf widthOriginal15 runOriginal15 safeOriginal15 stageWordsOriginal15)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

private abbrev limits := BufferBounds.bounds
private abbrev program := Kernels.original.surfaceBody

private def outputSwaps : List (RegName × RegName) :=
  [("r15_z", "r14_z"), ("r14_z", "r15_z"),
    ("r15_value", "r14_value"), ("r14_value", "r15_value")]

private def keySwaps : List (RegName × RegName) :=
  [("r14_z", "r37_z"), ("r37_z", "r14_z"),
    ("r14_value", "r37_value"), ("r37_value", "r14_value")]

private def keyRegions : List (RegionName × RegionName) :=
  [("vto_copy_5", "vto_copy_18"), ("vto_copy_18", "vto_copy_5")]

private def outputNames : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence outputSwaps
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), Equiv.refl _⟩

private def keyNames : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence keySwaps
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence keyRegions
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem outputBinding :
    ProgramCorrespondence outputNames (widthOriginal15 524288).surfaceBody ((program.drop 70).take 5) := by
  prove_gradient_correspondence

private theorem keyBinding :
    ProgramCorrespondence keyNames (ProjectionStep14.code "" 1048576).surfaceBody ((program.drop 177).take 5) := by
  prove_gradient_correspondence

attribute [local irreducible] runOriginal15 Kernels.original relabel in
theorem output (rest : Algebra Word) (s : State Word) (data : ReferenceWeights.RawOutput s) :
    ∃ t, Trace (backend rest) limits ((program.drop 70).take 5) s t ∧
      MemoryAs t "vto_copy_6" 524288 (fun _ => bf plus16) := by
  let seed := relabel outputNames.symm s
  let w := runOriginal15 (primitive rest) 524288 seed
  have safe := safeOriginal15 (primitive rest) 524288 seed (sourceBounds outputNames limits)
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have stored := stageWordsOriginal15 (primitive rest) 524288 seed (Nat.le_refl _)
    (source_memory (names := outputNames) rfl data)
  exact ⟨relabel outputNames w.val, outputBinding.transfer_trace (backend rest) limits s w.val w.property safe,
    target_memory (names := outputNames) rfl stored⟩

attribute [local irreducible] ProjectionStep14.evaluate Kernels.original relabel in
theorem key (rest : Algebra Word) (s : State Word) (data : ReferenceWeights.RawKey s) :
    ∃ t, Trace (backend rest) limits ((program.drop 177).take 5) s t ∧
      MemoryAs t "vto_copy_18" 1048576
        (fun i => bf (if i / 512 % 256 = 0 ∧ i % 512 = 0 then ScoreWitness.keyWeight else plus16)) := by
  let seed := relabel keyNames.symm s
  let w := ProjectionStep14.evaluate "" (primitive rest) 1048576 seed
  have safe := ProjectionStep14.safe "" (primitive rest) 1048576 seed (sourceBounds keyNames limits)
    (by decide +kernel) (Nat.le_refl _) (by decide +kernel)
  have stored := ProjectionStep14.words "" (primitive rest) 1048576 seed (Nat.le_refl _)
    (source_memory (names := keyNames) rfl data)
  exact ⟨relabel keyNames w.val, keyBinding.transfer_trace (backend rest) limits s w.val w.property safe,
    target_memory (names := keyNames) (by decide +kernel) stored⟩

#axiomsClean output
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_wgrad.ReferenceWeightCasts
