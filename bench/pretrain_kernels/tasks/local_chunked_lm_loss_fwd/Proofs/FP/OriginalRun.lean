import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.OriginalPrelude
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.OriginalChunk0
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original17Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original17ScalarWords

namespace VeriTile.Triton.FP.ChunkedLM
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 24000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (input : Entire s "input0" (bf plus16))
    (weights : Entire s "parameter0" (bf plus16)) (oldWeight : Entire s "vmul" (bf plus16))
    (labels : Entire s "parameter1" (signed 0)) (selected : Entire s "parameter2" (f32 one32)) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_chunked_lm_loss_fwd.Kernels.original.surfaceBody s t ∧ t.mem "out" 0=f32 originalWord := by
  obtain ⟨a,t0,m0,w0,f0⟩ := original_prelude rest b fit s weights oldWeight selected
  have x0 : Entire a "input0" (bf plus16) := by
    intro i
    rw [f0 "input0" i (by decide)]
    exact input i
  have l0 : Entire a "parameter1" (signed 0) := by
    intro i
    rw [f0 "parameter1" i (by decide)]
    exact labels i
  obtain ⟨t,t3,seen,_⟩ := original_chunk0 rest b fit a x0 w0 l0 m0
  obtain ⟨out,tx⟩ := stepOriginal17 rest b fit t
  have actual : out=(runOriginal17 rest 1 t).val :=
    resultOfRun tx (by rw [←widthOriginal17_exact]; exact (runOriginal17 rest 1 t).property)
  refine ⟨out,?_,?_⟩
  · rw [original_source]
    simpa only [List.append_assoc] using t0.concat (t3.concat tx.trace)
  · rw [actual]
    exact observe_original17 rest t originalWord seen

#axiomsClean original_run

end
end VeriTile.Triton.FP.ChunkedLM
