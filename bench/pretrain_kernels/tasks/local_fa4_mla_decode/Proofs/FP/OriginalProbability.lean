import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.ValueProducts
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.LogitWords
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Outputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original3Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original4Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original5Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original6Step

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_probabilities (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (scores : ∀ j : Fin 256, s.mem "vbmm" j.val=bf16Cell positiveInf16) (zero : ValueZeros s) :
    ∃ t, Trace (model rest) b (original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody) s t ∧ OriginalWeights t ∧ ValueZeros t := by
  obtain ⟨s3,t3⟩ := stepOriginal3 rest b fit s
  have actual3 : s3=(runOriginal3 rest 8192 s).val :=
    resultOfRun t3 (by rw [←widthOriginal3_exact]; exact (runOriginal3 rest 8192 s).property)
  obtain ⟨s4,t4⟩ := stepOriginal4 rest b fit s3
  have actual4 : s4=(runOriginal4 rest 8192 s3).val :=
    resultOfRun t4 (by rw [←widthOriginal4_exact]; exact (runOriginal4 rest 8192 s3).property)
  obtain ⟨s5,t5⟩ := stepOriginal5 rest b fit s4
  have actual5 : s5=(runOriginal5 rest 8192 s4).val :=
    resultOfRun t5 (by rw [←widthOriginal5_exact]; exact (runOriginal5 rest 8192 s4).property)
  obtain ⟨s6,t6⟩ := stepOriginal6 rest b fit s5
  have actual6 : s6=(runOriginal6 rest 8192 s5).val :=
    resultOfRun t6 (by rw [←widthOriginal6_exact]; exact (runOriginal6 rest 8192 s5).property)
  have scaled (j : Fin 256) : s3.mem "vmul" j.val=bf16Cell positiveInf16 := by
    rw [actual3]
    exact reference_scale rest 8192 s scores j (by have := j.isLt; omega)
  have logits (j : Fin 256) : s4.mem "vto_copy" j.val=f32Cell positiveInfinity := by
    rw [actual4]
    exact reference_widen rest 8192 s3 scaled j (by have := j.isLt; omega)
  have prob (j : Fin 256) : s5.mem "vsoftmax" j.val=f32Cell nan32 := by
    rw [actual5]
    exact original_softmax_row rest 8192 s4 logits j (by have := j.isLt; omega)
  refine ⟨s6,t3.trace.concat (t4.trace.concat (t5.trace.concat t6.trace)),?_,?_⟩
  · intro j
    rw [actual6]
    exact original_probability_bf16 rest 8192 s5 prob j (by have := j.isLt; omega)
  · intro i
    rw [t6.frame "input3" i (Or.inl (by decide)),t5.frame "input3" i (Or.inl (by decide)),
      t4.frame "input3" i (Or.inl (by decide)),t3.frame "input3" i (Or.inl (by decide))]
    exact zero i

#axiomsClean original_probabilities
end
end VeriTile.Triton.FP.FA4MLA.Decode
