import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.GroupAgreement

namespace VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.GroupAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

attribute [local irreducible] MomentumBlocks.candidateResultAt MomentumBlocks.originalCode
  MomentumBlocks.originalWrites in
theorem original_momentum (rest : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fits : Bounds limits) (s t : State Carrier)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (seedZeros : g.val ≠ 0 → ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (LaterMomentum.previous g) i.val).read .bf16 =
        MomentumBlocks.zeroWord (OriginalGram.model rest)) :
    MomentumBlocks.LaterGroupOutcome (OriginalGram.model rest) limits g s t 32768 131072
      (MomentumBlocks.originalCode g) (MomentumBlocks.originalWrites g) := by
  let M := OriginalGram.model rest
  have copy (p : Option ComputeDType) (x : Carrier) : M.cast p .bf16 .bf16 x = x :=
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same rest p .bf16 x
  by_cases first : g.val = 0
  · have group : g = 0 := Fin.ext first
    subst g
    exact MomentumBlocks.first_group M limits s t (fits.momentum 0) fits.candidateMomentum
      fits.candidateNorm.inputFits copy gradients
  · exact MomentumBlocks.later_group M limits g first s t (fits.momentum g) copy gradients
      (seedZeros first)

#axiomsClean original_momentum

end
end VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.GroupAgreement
