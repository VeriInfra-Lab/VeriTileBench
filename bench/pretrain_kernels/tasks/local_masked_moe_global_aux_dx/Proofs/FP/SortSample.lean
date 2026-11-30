import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortResult
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortWitness
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Triton.FP.MaskedSeqAuxBackward.Sort
open CounterexampleInputs (model)

noncomputable section
set_option maxRecDepth 18000

theorem sort_sample (valueStem indexStem : String) (rest : Algebra Word) (d : Regions)
    (b : RegionName → Nat) (fits : SortBounds d b) (s : State Word) (keeps : d.clean ≠ d.value)
    (values : ∀ i : Fin 512, (s.mem d.clean i.val).read .real = SortWitness.scores i) :
    ∃ t, Trace (model rest) b (valueCode valueStem d ++ indexCode indexStem d) s t ∧
      Frames [(d.value, 512), (d.index, 512)] s t ∧
      ∀ i : Fin 512, t.mem d.index i.val =
        Cell.mk .int (sortedCount wordEq wordLt SortWitness.scores (i, PUnit.unit)) := by
  obtain ⟨a, before, keepBefore, _⟩ :=
    executeSortValues valueStem (model rest) wordEq wordLt d b fits s SortWitness.scores values
  have still (i : Fin 512) : (a.mem d.clean i.val).read .real = SortWitness.scores i := by
    rw [keepBefore d.clean i.val (by
      intro w written
      simp only [List.mem_singleton] at written
      subst w
      exact Or.inl keeps)]
    exact values i
  obtain ⟨t, after, keepAfter, indices⟩ :=
    executeSortIndices indexStem (model rest) wordEq wordLt d b fits a SortWitness.scores still
  rw [rankModel_eq_model] at before after
  exact ⟨t, before.concat after, keepBefore.append keepAfter, indices⟩

#axiomsClean sort_sample

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.SortExecution
