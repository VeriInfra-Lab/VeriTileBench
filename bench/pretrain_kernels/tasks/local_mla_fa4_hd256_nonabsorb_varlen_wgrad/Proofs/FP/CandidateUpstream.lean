import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateUpstream

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_bf16_terms)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceGradientProjection

noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := WitnessInput.bounds

private def registers : List (RegName × RegName) :=
  ["_row", "_col", "_lane", "_left", "_right", "_value"].flatMap fun suffix =>
    [("r80" ++ suffix, "r96" ++ suffix), ("r96" ++ suffix, "r80" ++ suffix)]

private def regions : List (RegionName × RegionName) :=
  [("vmm_5", "candidate_vmm_4"), ("candidate_vmm_4", "vmm_5"),
   ("vto_copy_6", "candidate_vto_copy_6"), ("candidate_vto_copy_6", "vto_copy_6")]

private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev chunk := (Kernels.candidate.surfaceBody.drop 494).take 8

private theorem binding : ProgramCorrespondence names (code 128 2048).surfaceBody chunk := by
  prove_gradient_correspondence

private theorem injective_address (rows cols : Nat) (fit : cols ≤ 2048) :
    Function.Injective (fun i : TileIndex [rows, cols] => i.1.val * 2048 + i.2.1.val) := by
  intro x y equal
  change x.1.val * 2048 + x.2.1.val = y.1.val * 2048 + y.2.1.val at equal
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word_at (rest : Algebra Word) (rows cols : Nat) (fit : cols ≤ 2048) (s : State Word) (axes : Axes rows cols s)
    (input : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (weight : MemoryAs s "vto_copy_6" 1048576 (fun _ => bf plus16))
    (i : TileIndex [rows, cols]) :
    (evaluate (primitive rest) rows cols s axes).val.mem "vmm_5" (i.1.val * 2048 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "vmm_5" (fun j : TileIndex [rows, cols] => j.1.val * 2048 + j.2.1.val)
    _ _ i (injective_address rows cols fit)]
  try dsimp only
  apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 (primitive rest) (by decide : 0 < 512)
  intro j
  let x := (i.1.val * 512 + j.val) / 512 % 128 * 512 + j.val % 512
  let y := j.val % 512 * 2048 + i.2.1.val % 2048
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "input1" x).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "vto_copy_6" y).read .bf16).bf) = _
  rw [input x (by dsimp [x]; omega), weight y (by dsimp [y]; omega)]
  simp only [read_bf]
  exact zero_bf16_terms

private theorem prepare_memory (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    (prepare (primitive rest) rows cols s).val.mem = s.mem := rfl

attribute [local irreducible] prepare evaluate in
private theorem tile (rest : Algebra Word) (rows cols : Nat) (seed : State Word)
    (caps : RegionName → Nat) (rh : rows ≤ 128) (ch : cols ≤ 2048)
    (xcap : 65536 ≤ caps "input1") (wcap : 1048576 ≤ caps "vto_copy_6") (ocap : 262144 ≤ caps "vmm_5")
    (grad : MemoryAs seed "input1" 65536 (fun _ => bf plus16))
    (weights : MemoryAs seed "vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) caps (code rows cols).surfaceBody seed t ∧
      ∀ i : TileIndex [rows,cols], t.mem "vmm_5" (i.1.val * 2048 + i.2.1.val) = bf plus16 := by
  let p := prepare (primitive rest) rows cols seed
  let ax := axes_ready (primitive rest) rows cols seed
  let t := evaluate (primitive rest) rows cols p.val ax
  have first : Trace (backend rest) caps (axesCode rows cols) seed p.val :=
    ⟨p.property, prepare_safe (primitive rest) rows cols seed caps⟩
  have dot : Trace (backend rest) caps (bodyCode rows cols) p.val t.val :=
    ⟨t.property, evaluate_safe (primitive rest) rows cols p.val ax caps rh ch xcap wcap ocap⟩
  have mem := prepare_memory rest rows cols seed
  have x : MemoryAs p.val "input1" 65536 (fun _ => bf plus16) := fun j h => (congrFun (congrFun mem _) j).trans (grad j h)
  have w : MemoryAs p.val "vto_copy_6" 1048576 (fun _ => bf plus16) := fun j h => (congrFun (congrFun mem _) j).trans (weights j h)
  exact ⟨t.val, (partition rows cols).symm ▸ first.concat dot, word_at rest rows cols ch p.val ax x w⟩

attribute [local irreducible] relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 1048576 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds chunk s t ∧
      MemoryAs t "candidate_vmm_4" 262144 (fun _ => bf plus16) := by
  obtain ⟨t, ran, cells⟩ := tile rest 128 2048 (relabel names.symm s) (sourceBounds names bounds)
    (Nat.le_refl _) (Nat.le_refl _) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (source_memory (names := names) (by decide +kernel) gradient)
    (source_memory (names := names) (by decide +kernel) weight)
  refine ⟨relabel names t, binding.transfer_trace (backend rest) bounds s t ran.ran ran.safe, ?_⟩
  intro j live
  let i : TileIndex [128, 2048] :=
    (⟨j / 2048, by omega⟩, ⟨j % 2048, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have offset : i.1.val * 2048 + i.2.1.val = j := by dsimp [i]; omega
  have word := cells i
  rw [offset] at word
  exact (relabel_mem names t "vmm_5" j).trans word

#axiomsClean binding
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.CandidateUpstream
