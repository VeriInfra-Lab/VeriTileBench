import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalPrefix
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalProbability
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original7Schedule
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original8Step
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep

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

theorem original_run (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (selected : SelectedInputs s) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_fa4_mla_decode.Kernels.original.surfaceBody s t ∧
      t.mem "out" 0=bf16Cell referenceNan := by
  obtain ⟨s2,t0,score,zero2⟩ := original_prefix rest b fit s selected
  obtain ⟨s6,t3,weights,zero6⟩ := original_probabilities rest b fit s2 score zero2
  obtain ⟨s7,t7,_,value⟩ := execute_original7_grouped rest b fit s6 weights zero6
  obtain ⟨s8,t8⟩ := stepOriginal8 rest b fit s7
  have actual8 : s8=(runOriginal8 rest 16384 s7).val :=
    resultOfRun t8 (by rw [←widthOriginal8_exact]; exact (runOriginal8 rest 16384 s7).property)
  refine ⟨s8,?_,?_⟩
  · rw [original_source]
    simpa only [List.append_assoc] using t0.concat (t3.concat (t7.concat t8.trace))
  · rw [actual8]
    exact original_output0 rest 16384 s7 value (by decide)

#axiomsClean original_run
end
end VeriTile.Triton.FP.FA4MLA.Decode
