import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original5Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original6Step
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original7Step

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

theorem originalLogits (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (scores : DotRow4 s) (flags : OriginalFlags s) (zero : ValueZeros s) :
    ∃ t, Trace (model rest) b (original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody) s t ∧
      (∀ j : Fin 128, t.mem "vto_copy" j.val=f32Cell (additiveLogit j)) ∧ ValueZeros t := by
  obtain ⟨s5,t5⟩ := stepOriginal5 rest b fit s
  have actual5 : s5=(runOriginal5 rest 262144 s).val :=
    resultOfRun t5 (by rw [←widthOriginal5_exact]; exact (runOriginal5 rest 262144 s).property)
  obtain ⟨s6,t6⟩ := stepOriginal6 rest b fit s5
  have actual6 : s6=(runOriginal6 rest 262144 s5).val :=
    resultOfRun t6 (by rw [←widthOriginal6_exact]; exact (runOriginal6 rest 262144 s5).property)
  obtain ⟨s7,t7⟩ := stepOriginal7 rest b fit s6
  have actual7 : s7=(runOriginal7 rest 262144 s6).val :=
    resultOfRun t7 (by rw [←widthOriginal7_exact]; exact (runOriginal7 rest 262144 s6).property)
  have scaled : ∀ j : Fin 128, s5.mem "vmul" j.val=bf16Cell (firstScores j) := by
    intro j
    rw [actual5]
    exact original_scale_word rest 262144 s scores j (by have := j.isLt; omega)
  have mask : OriginalFlags s5 := by
    intro j
    rw [t5.frame "vmasked_fill" j.val (Or.inl (by decide))]
    exact flags j
  have masked : ∀ j : Fin 128, s6.mem "vadd" j.val=bf16Cell (masked16 j) := by
    intro j
    rw [actual6]
    exact original_apply_mask rest 262144 s5 scaled mask j (by have := j.isLt; omega)
  refine ⟨s7,t5.trace.concat (t6.trace.concat t7.trace),?_,?_⟩
  · intro j
    rw [actual7]
    exact original_logit_word rest 262144 s6 masked j (by have := j.isLt; omega)
  · intro i
    rw [t7.frame "input3" i (Or.inl (by decide)),t6.frame "input3" i (Or.inl (by decide)),
      t5.frame "input3" i (Or.inl (by decide))]
    exact zero i

#axiomsClean originalLogits

end
end VeriTile.Triton.FP.FA4MLA.Prefill
