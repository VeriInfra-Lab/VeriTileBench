import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.RenamingTable
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RenamedMemory

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateUpstream

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (zero_bf16_terms)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open ReferenceGradientProjection

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := BufferBounds.bounds

private def registers : List (RegName × RegName) :=
  ["_row", "_col", "_lane", "_left", "_right", "_value"].flatMap fun suffix =>
    [("r80" ++ suffix, "r62" ++ suffix), ("r62" ++ suffix, "r80" ++ suffix)]

private def regions : List (RegionName × RegionName) :=
  [("vmm_5", "candidate_vmm_10"), ("candidate_vmm_10", "vmm_5"),
   ("vto_copy_6", "candidate_vto_copy_6"), ("candidate_vto_copy_6", "vto_copy_6")]

private def names : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence registers
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence regions
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

abbrev chunk := (Kernels.candidate.surfaceBody.drop 320).take 8

private theorem binding : ProgramCorrespondence names (code 128 1024).surfaceBody chunk := by
  prove_gradient_correspondence

private theorem injective_address :
    Function.Injective (fun i : TileIndex [128, 1024] => i.1.val * 1024 + i.2.1.val) := by
  intro x y equal
  change x.1.val * 1024 + x.2.1.val = y.1.val * 1024 + y.2.1.val at equal
  have hx := x.2.1.isLt
  have hy := y.2.1.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _))

private theorem word_at (rest : Algebra Word) (s : State Word) (axes : Axes 128 1024 s)
    (input : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (weight : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16))
    (i : TileIndex [128, 1024]) :
    (evaluate (primitive rest) 128 1024 s axes).val.mem "vmm_5" (i.1.val * 1024 + i.2.1.val) =
      bf plus16 := by
  simp only [evaluate]
  erw [State.scatter_readback "vmm_5" (fun j : TileIndex [128, 1024] => j.1.val * 1024 + j.2.1.val)
    _ _ i injective_address]
  try dsimp only
  apply local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot.bf16 (primitive rest) (by decide : 0 < 512)
  intro j
  let x := (i.1.val * 512 + j.val) / 512 % 128 * 512 + j.val % 512
  let y := j.val % 512 * 1024 + i.2.1.val % 1024
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "input1" x).read .bf16).bf)
    (FP.cast .fp32 .ieeeValue ((s.mem "vto_copy_6" y).read .bf16).bf) = _
  rw [input x (by dsimp [x]; omega), weight y (by dsimp [y]; omega)]
  simp only [read_bf]
  exact zero_bf16_terms

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (gradient : MemoryAs s "input1" 65536 (fun _ => bf plus16))
    (weight : MemoryAs s "candidate_vto_copy_6" 524288 (fun _ => bf plus16)) :
    ∃ t, Trace (backend rest) bounds chunk s t ∧
      MemoryAs t "candidate_vmm_10" 131072 (fun _ => bf plus16) := by
  let seed := relabel names.symm s
  let p := prepare (primitive rest) 128 1024 seed
  let axes := axes_ready (primitive rest) 128 1024 seed
  let t := evaluate (primitive rest) 128 1024 p.val axes
  let caps := sourceBounds names bounds
  have axesTrace : Trace (backend rest) caps (axesCode 128 1024) seed p.val :=
    ⟨p.property, prepare_safe (primitive rest) 128 1024 seed caps⟩
  have dot : Trace (backend rest) caps (bodyCode 128 1024) p.val t.val :=
    ⟨t.property, evaluate_safe (primitive rest) 128 1024 p.val axes caps (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have ran : Trace (backend rest) caps (code 128 1024).surfaceBody seed t.val := by
    rw [partition]
    exact axesTrace.concat dot
  have x : MemoryAs p.val "input1" 65536 (fun _ => bf plus16) :=
    source_memory (names := names) rfl gradient
  have y : MemoryAs p.val "vto_copy_6" 524288 (fun _ => bf plus16) :=
    source_memory (names := names) rfl weight
  refine ⟨relabel names t.val, binding.transfer_trace (backend rest) bounds s t.val ran.ran ran.safe, ?_⟩
  intro j live
  let i : TileIndex [128, 1024] :=
    (⟨j / 1024, by omega⟩, ⟨j % 1024, Nat.mod_lt _ (by decide)⟩, PUnit.unit)
  have offset : i.1.val * 1024 + i.2.1.val = j := by dsimp [i]; omega
  have word := word_at rest p.val axes x y i
  rw [offset] at word
  exact (relabel_mem names t.val "vmm_5" j).trans word

#axiomsClean binding
#axiomsClean word_at
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.CandidateUpstream
