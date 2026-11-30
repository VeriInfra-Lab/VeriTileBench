import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalLogits
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original8Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original9Step

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem originalProbability (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (logits : ∀ j : Fin 128, s.mem "vto_copy" j.val=f32Cell (additiveLogit j)) (zero : ValueZeros s) :
    ∃ t, Trace (model rest) b (original8.surfaceBody ++ original9.surfaceBody) s t ∧
      ReferenceWeights t ∧ ValueZeros t := by
  obtain ⟨s8,t8⟩ := stepOriginal8 rest b fit s
  have actual8 : s8=(runOriginal8 rest 262144 s).val :=
    resultOfRun t8 (by rw [←widthOriginal8_exact]; exact (runOriginal8 rest 262144 s).property)
  obtain ⟨s9,t9⟩ := stepOriginal9 rest b fit s8
  have actual9 : s9=(runOriginal9 rest 262144 s8).val :=
    resultOfRun t9 (by rw [←widthOriginal9_exact]; exact (runOriginal9 rest 262144 s8).property)
  have prob : ∀ j : Fin 128, s8.mem "vsoftmax" j.val=f32Cell nan32 := by
    intro j
    rw [actual8]
    exact original_softmax_row rest 262144 s logits j (by have := j.isLt; omega)
  refine ⟨s9,t8.trace.concat t9.trace,?_,?_⟩
  · intro j
    rw [actual9]
    exact original_probability_bf16 rest 262144 s8 prob j (by have := j.isLt; omega)
  · intro i
    rw [t9.frame "input3" i (Or.inl (by decide)),t8.frame "input3" i (Or.inl (by decide))]
    exact zero i

#axiomsClean originalProbability

end
end VeriTile.Triton.FP.FA4MLA.Prefill
