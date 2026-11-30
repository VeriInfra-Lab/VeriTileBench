import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.GroupAgreement

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)

noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 140000

private theorem first_source : MomentumBlocks.originalCode 0 =
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalCode 0 := rfl

attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateResultAt MomentumBlocks.originalCode
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites in
theorem original_momentum (rest : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (fits : Bounds limits) (s t : State Carrier)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (seedZeros : g.val ≠ 0 → ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.LaterMomentum.previous g) i.val).read .bf16 =
        VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.zeroWord (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest)) :
    VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.LaterGroupOutcome
      (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest) limits g s t 32768 131072
      (MomentumBlocks.originalCode g) (VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.originalWrites g) := by
  let M := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.OriginalGram.model rest
  have copy (p : Option ComputeDType) (x : Carrier) : M.cast p .bf16 .bf16 x = x :=
    VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph.cast_same rest p .bf16 x
  by_cases first : g.val = 0
  · have group : g = 0 := Fin.ext first
    subst g
    rw [first_source]
    exact VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.first_group
      M limits s t (fits.momentum 0) fits.candidateMomentum fits.candidateNorm.inputFits copy gradients
  · exact MomentumBlocks.later_group M limits g first s t (fits.momentum g) copy gradients
      (seedZeros first)

#axiomsClean first_source
#axiomsClean original_momentum

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.GroupAgreement
