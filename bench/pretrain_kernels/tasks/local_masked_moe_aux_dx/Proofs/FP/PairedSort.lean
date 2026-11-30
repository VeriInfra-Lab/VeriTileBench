import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DensePrefix
import bench.pretrain_kernels.tasks.local_masked_moe_seq_aux_dx.Proofs.FP.SortModel
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_native_norm_fwd.Proofs.FP.MemoryPairs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm (RegionPair StageResult)
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open StageSources

open VeriTile.Triton.FP.MaskedSeqAuxBackward

noncomputable section
set_option maxRecDepth 22000

abbrev originalSort := Sort.originalRegions
abbrev candidateSort := Sort.candidateRegions

def written9 : RegionPair := ⟨originalSort.value, candidateSort.value, 512⟩
def written10 : RegionPair := ⟨originalSort.index, candidateSort.index, 512⟩

theorem original9_source : originalStages[9]! = (Sort.valueSource 512 originalSort).surfaceBody := rfl
theorem candidate9_source : candidateStages[9]! = (Sort.valueSource 512 candidateSort).surfaceBody := rfl
theorem original10_source : originalStages[10]! = (Sort.indexSource 512 originalSort).surfaceBody := rfl
theorem candidate10_source : candidateStages[10]! = (Sort.indexSource 512 candidateSort).surfaceBody := rfl

theorem rank_model (rest : Algebra Word) :
    Sort.rankModel (model rest) Sort.wordEq Sort.wordLt = model rest := by
  let M := model rest
  have eq : (fun p dtype => if dtype = .real then some Sort.wordEq else M.compareEq p dtype) =
      M.compareEq := by
    funext p dtype
    by_cases real : dtype = .real
    · subst dtype
      rfl
    · exact if_neg real
  have lt : (fun p dtype => if dtype = .real then some Sort.wordLt else M.compareLt p dtype) =
      M.compareLt := by
    funext p dtype
    by_cases real : dtype = .real
    · subst dtype
      rfl
    · exact if_neg real
  have load : id = M.fp32Load := rfl
  change Sort.rankModel M Sort.wordEq Sort.wordLt = M
  unfold Sort.rankModel
  rw [eq, lt, load]

private theorem sort_single_frame {s t : State Word} {r : RegionName} {i : Nat} {dest : RegionName}
    (frame : Frames [(dest, 512)] s t) (outside : r ≠ dest ∨ 512 ≤ i) : t.mem r i = s.mem r i :=
  frame r i (by
    intro w written
    simp only [List.mem_singleton] at written
    subst w
    exact outside)

theorem pairedStage9 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (left : Sort.SortBounds originalSort bounds) (right : Sort.SortBounds candidateSort bounds)
    (same : ∀ i, i < 512 → s.mem originalSort.clean i = t.mem candidateSort.clean i) :
    ∃ a b, StageResult (model rest) bounds originalStages[9]! candidateStages[9]! written9 s t a b := by
  let values : Sort.Clean Word := fun i => (s.mem originalSort.clean i.val).read .real
  have rightValues (i : Fin 512) : (t.mem candidateSort.clean i.val).read .real = values i :=
    congrArg (fun c : Cell Word => c.read .real) (same i.val i.isLt).symm
  obtain ⟨a, ra, fa, va⟩ := Sort.sort_values (model rest) Sort.wordEq Sort.wordLt
    originalSort bounds left s values (fun _ => rfl)
  obtain ⟨b, rb, fb, vb⟩ := Sort.sort_values (model rest) Sort.wordEq Sort.wordLt
    candidateSort bounds right t values rightValues
  rw [rank_model rest] at ra rb
  rw [original9_source, candidate9_source]
  refine ⟨a, b, ra, rb, ?_, ?_, ?_⟩
  · intro i hi
    exact (va ⟨i, hi⟩).trans (vb ⟨i, hi⟩).symm
  · intro r i out
    exact sort_single_frame fa out
  · intro r i out
    exact sort_single_frame fb out

theorem pairedStage10 (rest : Algebra Word) (bounds : RegionName → Nat) (s t : State Word)
    (left : Sort.SortBounds originalSort bounds) (right : Sort.SortBounds candidateSort bounds)
    (same : ∀ i, i < 512 → s.mem originalSort.clean i = t.mem candidateSort.clean i) :
    ∃ a b, StageResult (model rest) bounds originalStages[10]! candidateStages[10]! written10 s t a b := by
  let values : Sort.Clean Word := fun i => (s.mem originalSort.clean i.val).read .real
  have rightValues (i : Fin 512) : (t.mem candidateSort.clean i.val).read .real = values i :=
    congrArg (fun c : Cell Word => c.read .real) (same i.val i.isLt).symm
  obtain ⟨a, ra, fa, va⟩ := Sort.sort_indices (model rest) Sort.wordEq Sort.wordLt
    originalSort bounds left s values (fun _ => rfl)
  obtain ⟨b, rb, fb, vb⟩ := Sort.sort_indices (model rest) Sort.wordEq Sort.wordLt
    candidateSort bounds right t values rightValues
  rw [rank_model rest] at ra rb
  rw [original10_source, candidate10_source]
  refine ⟨a, b, ra, rb, ?_, ?_, ?_⟩
  · intro i hi
    exact (va ⟨i, hi⟩).trans (vb ⟨i, hi⟩).symm
  · intro r i out
    exact sort_single_frame fa out
  · intro r i out
    exact sort_single_frame fb out

#axiomsClean original9_source
#axiomsClean candidate9_source
#axiomsClean original10_source
#axiomsClean candidate10_source
#axiomsClean pairedStage9
#axiomsClean pairedStage10

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
