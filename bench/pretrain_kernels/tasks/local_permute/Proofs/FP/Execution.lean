import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Original
import bench.pretrain_kernels.tasks.local_permute.Proofs.FP.Transfers

namespace VeriTile.Triton.FP.PermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem executeCandidate (rest : Algebra Word) (b : RegionName→Nat) (size : Capacities b) :
    ∃ out, Trace (profile rest) b
      VeriTile.Bench.PretrainKernels.local_permute.Kernels.candidate.surfaceBody sample out ∧
      out.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  obtain ⟨before,firstStages,negative⟩ := prefix_trace rest b size
  obtain ⟨converted,cast,words⟩ := cast_inputs rest b size before negative
  obtain ⟨indexed,indices,unchanged⟩ := reorder rest b size converted words
  obtain ⟨gathered,read,signs⟩ := gather rest b size indexed unchanged
  obtain ⟨accumulated,sum,zeroes⟩ := scatter8Execution rest gathered b size.tokenIndices size.gathered signs size.accumulated
  obtain ⟨out,returned,checked⟩ := write_positive rest b size accumulated (zeroes ⟨0,by decide⟩)
  refine ⟨out,?_,checked⟩
  have trace := firstStages.concat (cast.concat (indices.concat (read.concat (sum.concat returned))))
  simpa only [candidate_source,prefixCode,reorderCode,List.append_assoc] using trace

#axiomsClean executeOriginal
#axiomsClean executeCandidate

end
end VeriTile.Triton.FP.PermutePair
