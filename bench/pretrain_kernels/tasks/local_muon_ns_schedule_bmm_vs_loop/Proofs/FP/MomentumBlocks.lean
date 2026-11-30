import bench.pretrain_kernels.tasks.local_muon_ns_schedule_bmm_vs_loop.Proofs.FP.MomentumSources

namespace VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.MomentumBlocks

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open VeriTile.Bench.PretrainKernels.local_muon_syrk_gram.SourceGraph.Graph (Carrier)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open LaterMomentum (previous next computed input)
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks (Bounds LaterGroupOutcome ZeroAfter zeroWord
  candidateResult candidateResultAt candidateWrites originalWrites)


noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

attribute [local irreducible] LaterGroupOutcome StageSources.originalStages originalCode in
theorem later_group (M : Algebra Carrier) (limits : RegionName → Nat) (g : Fin 4)
    (nonzero : g.val ≠ 0) (s t : State Carrier) (fit : Bounds limits g)
    (copyCast : ∀ (p : Option ComputeDType) (x : Carrier), M.cast p .bf16 .bf16 x = x)
    (gradients : ∀ i < 131072, s.mem "input0" i = t.mem "input0" i)
    (zeros : ∀ i : Fin 131072, g.val ≤ i.val / 32768 →
      (s.mem (previous g) i.val).read .bf16 = zeroWord M) :
    LaterGroupOutcome M limits g s t 32768 131072 (originalCode g) (originalWrites g) := by
  have group := g.isLt
  have writeFits (i : Nat) (inside : i < 32768) : g.val * 32768 + i < 131072 := by omega
  exact VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.later_group_with_code M limits g (registerStem g) s t fit 32768 131072
    (originalCode g) (originalWrites g) (original_later_source g nonzero) rfl
    (Nat.le_refl _) (Nat.le_refl _) writeFits copyCast gradients zeros

attribute [local irreducible] StageSources.candidateStages candidateCode
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateCode
  VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidateResultAt in
theorem candidate_trace (M : Algebra Carrier) (limits : RegionName → Nat) (s : State Carrier)
    (gradients : 131072 ≤ limits "input0") (stored : 131072 ≤ limits "candidate_vlerp")
    (inputFits : 131072 ≤ limits "candidate_vlerp_1") :
    Trace M limits candidateCode s (candidateResult M s) ∧ Frames candidateWrites s (candidateResult M s) := by
  obtain ⟨ran, frame⟩ := VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop.MomentumBlocks.candidate_trace M limits s gradients stored inputFits
  exact ⟨Eq.mp (congrArg (fun code => Trace M limits code s (candidateResult M s)) candidate_source) ran, frame⟩

#axiomsClean later_group
#axiomsClean candidate_trace

end
end VeriTile.Bench.PretrainKernels.local_muon_ns_schedule_bmm_vs_loop.MomentumBlocks
