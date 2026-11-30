import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OriginalPrelude
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.OriginalChunk0

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model bf f32 pred signed Filled Entire vocabSize)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_run (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word) (input : ∀ i, s.mem "input0" i = bf (inputWord i))
    (weights : Entire s "parameter0" (bf plus16)) (oldWeight : Entire s "vmul" (bf plus16))
    (labels : Entire s "parameter1" (signed 0))
    (selected : Entire s "parameter2" (f32 one32)) (upstream : Entire s "input1" (bf upstream16)) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_wgrad.Kernels.original.surfaceBody s t ∧ t.mem "out" 64=bf plus16 := by
  obtain ⟨a,firstTrace,ws,ms,fr⟩ := original_prelude rest b fit s weights oldWeight selected
  have xs : ∀ i, a.mem "input0" i = bf (inputWord i) := by
    intro i
    rw [fr "input0" i (by decide)]
    exact input i
  have ls : Entire a "parameter1" (signed 0) := by
    intro i
    rw [fr "parameter1" i (by decide)]
    exact labels i

  have us : Entire a "input1" (bf upstream16) := by
    intro i
    rw [fr "input1" i (by decide)]
    exact upstream i
  obtain ⟨out,chunk,seen,_⟩ := original_chunk0 rest b fit a xs ls ws ms us
  refine ⟨out,?_,seen⟩
  rw [original_source]
  simpa only [List.append_assoc] using firstTrace.concat chunk

#axiomsClean original_run

end
end VeriTile.Triton.FP.ChunkedLM.WGrad
