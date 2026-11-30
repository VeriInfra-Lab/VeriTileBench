import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalValueTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.MatrixReuse
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.OriginalPublish

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalOutput

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf nan16 headLane memory_preserve)
open VeriTile.Triton.FP.HD256NonAbsorbScore (projectionModel projectionRest)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

structure Inputs (s : State Word) : Prop where
  weights : MemoryAs s "vto_copy_23" 264192 (fun _ => bf nan16)
  heads : MemoryAs s "vmm_3" 524288
    (fun i => bf (headLane Bool.false (decide (i % 256 = 0))))
  outputWeights : MemoryAs s "vto_copy_6" 524288 (fun _ => bf plus16)

structure Capacity (limits : RegionName → Nat) : Prop where
  weights : 264192 ≤ limits "vto_copy_23"
  heads : 524288 ≤ limits "vmm_3"
  valueProduct : 262144 ≤ limits "vbmm_1"
  outputWeights : 524288 ≤ limits "vto_copy_6"
  outputProduct : 131072 ≤ limits "vmm_4"
  output : 131072 ≤ limits "out"

private theorem value_source :
    StageSources.originalStages[63]! = (Kernels.original.surfaceBody.drop 333).take 4 := rfl

private theorem tail_source :
    (Kernels.original.surfaceBody.drop 333).take 4 ++
      ((Kernels.original.surfaceBody.drop 337).take 8 ++
        (Kernels.original.surfaceBody.drop 345).take 4) =
      Kernels.original.surfaceBody.drop 333 := rfl

theorem execute (rest : Algebra Word) (limits : RegionName → Nat) (s : State Word)
    (inputs : Inputs s) (capacity : Capacity limits) :
    ∃ t, Trace (projectionModel rest) limits (Kernels.original.surfaceBody.drop 333) s t ∧
      t.mem "out" 0 = bf nan16 := by
  obtain ⟨product, ranProduct, valueFrame, words⟩ := SinkValueOutput.runOutputOriginal60
    rest limits s inputs.weights inputs.heads capacity.weights capacity.heads capacity.valueProduct
  have independent : ("vto_copy_6" : RegionName) ≠ "vbmm_1" := by decide
  have outWeights := memory_preserve valueFrame independent inputs.outputWeights
  obtain ⟨projected, ranProjection, observed⟩ := MatrixReuse.execute (projectionRest rest)
    limits product words outWeights capacity.valueProduct capacity.outputWeights capacity.outputProduct
  obtain ⟨t, ranPublish, output⟩ := OriginalPublish.execute (projectionRest rest)
    limits projected capacity.outputProduct capacity.output observed
  have head : Trace (projectionModel rest) limits ((Kernels.original.surfaceBody.drop 333).take 4)
      s product := value_source ▸ ranProduct
  have fullTrace := head.concat (ranProjection.concat ranPublish)
  exact ⟨t, tail_source ▸ fullTrace, output⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd.OriginalOutput
