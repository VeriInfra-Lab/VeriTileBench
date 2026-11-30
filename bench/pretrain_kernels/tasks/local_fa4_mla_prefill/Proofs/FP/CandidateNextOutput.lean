import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate29Frame

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidateNextOutput (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)  :
    ∃ t, Trace (model rest) b (candidate29.surfaceBody) s t ∧
      t.mem "candidate_vmm" 0 = s.mem "candidate_vmm" 0 := by
  obtain ⟨s29,t29,f29⟩ := execute_candidate29 rest b fit s
  refine ⟨s29,t29,?_⟩
  rw [f29 "candidate_vmm" 0 (by decide)]

#axiomsClean candidateNextOutput

end
end VeriTile.Triton.FP.FA4MLA.Prefill
