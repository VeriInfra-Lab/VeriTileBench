import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.DenseBlock07

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 23000000

theorem dense_original_source : (StageSources.originalStages.take 9).flatten =
    original0.surfaceBody ++ original1.surfaceBody ++ original2.surfaceBody ++ original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++ original8.surfaceBody := rfl

theorem dense_candidate_source : (StageSources.candidateStages.take 9).flatten =
    candidate0.surfaceBody ++ candidate1.surfaceBody ++ candidate2.surfaceBody ++ candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody := rfl

theorem execute (rest : Algebra Word) (bounds : RegionName→Nat) (caps : Capacities bounds)
    (s : State Word) :
    ∃ a b, Trace (model rest) bounds (StageSources.originalStages.take 9).flatten s a ∧
      Trace (model rest) bounds (StageSources.candidateStages.take 9).flatten s b ∧
      ReadsAgree active9 a b ∧ FrameOriginal writes9 s a ∧ FrameCandidate writes9 s b := by
  obtain ⟨a0,b0,traceA0,traceB0,read0,keepA0,keepB0⟩ :=
    executeBlock0 rest bounds caps s s s s (active_initial s) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  obtain ⟨a7,b7,traceA7,traceB7,read7,keepA7,keepB7⟩ :=
    executeBlock7 rest bounds caps s s a0 b0 read0 keepA0 keepB0
  rw [dense_original_source,dense_candidate_source]
  simp only [List.append_assoc]
  have first := traceA0.concat (traceA7)
  have second := traceB0.concat (traceB7)
  refine ⟨a7,b7,?_,?_,read7,keepA7,keepB7⟩
  · simpa only [List.append_assoc] using first
  · simpa only [List.append_assoc] using second

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
