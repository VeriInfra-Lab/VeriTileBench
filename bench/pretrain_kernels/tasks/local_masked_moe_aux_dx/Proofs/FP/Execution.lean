import bench.pretrain_kernels.tasks.local_masked_moe_aux_dx.Proofs.FP.RoutingBlock35

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.FA4NativeNorm
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open StageSources
noncomputable section
set_option maxRecDepth 31000
set_option maxHeartbeats 30000000

theorem original_blocks : originalStages.flatten =
    (originalStages.take 9).flatten ++ (originalStages[9]! ++ originalStages[10]! ++ original11.surfaceBody ++ originalStages[12]!) ++ (original13.surfaceBody ++ original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ originalStages[17]!) ++ ((originalStages.drop 18).take 3).flatten ++ (original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody) ++ (original28.surfaceBody ++ original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++ original33.surfaceBody ++ original34.surfaceBody) ++ (original35.surfaceBody ++ original36.surfaceBody ++ original37.surfaceBody ++ original38.surfaceBody ++ original39.surfaceBody ++ original40.surfaceBody ++ original41.surfaceBody) := rfl

theorem candidate_blocks : candidateStages.flatten =
    (candidateStages.take 9).flatten ++ (candidateStages[9]! ++ candidateStages[10]! ++ candidate11.surfaceBody ++ candidateStages[12]!) ++ (candidate13.surfaceBody ++ candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidateStages[17]!) ++ (((candidateStages.drop 18).take 3).flatten ++ ((candidateStages.drop 21).take 3).flatten) ++ (candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody) ++ (candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody ++ candidate33.surfaceBody ++ candidate34.surfaceBody) ++ (candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody) := rfl

theorem executeAll (rest : Algebra Word) (bounds : RegionName → Nat) (c : RemainingCaps bounds)
    (s : State Word) :
    ∃ a b, Trace (model rest) bounds Kernels.original.surfaceBody s a ∧
      Trace (model rest) bounds Kernels.candidate.surfaceBody s b ∧
      written41.ReadsAgree a b ∧ FrameOriginal writes42 s a ∧ FrameCandidate writes42 s b := by
  obtain ⟨a9, b9, ta9, tb9, h9, fa9, fb9⟩ := execute rest bounds c.dense s
  obtain ⟨a13, b13, ta13, tb13, h13, fa13, fb13⟩ :=
    runBlock09 rest bounds c s s a9 b9 h9 fa9 fb9
  obtain ⟨a18, b18, ta18, tb18, h18, fa18, fb18⟩ :=
    runBlock13 rest bounds c s s a13 b13 h13 fa13 fb13
  obtain ⟨a21, b21, ta21, tb21, h21, fa21, fb21⟩ :=
    runNormalization rest bounds c.norm s s a18 b18 h18 fa18 fb18
  obtain ⟨a28, b28, ta28, tb28, h28, fa28, fb28⟩ :=
    runBlock21 rest bounds c s s a21 b21 h21 fa21 fb21
  obtain ⟨a35, b35, ta35, tb35, h35, fa35, fb35⟩ :=
    runBlock28 rest bounds c s s a28 b28 h28 fa28 fb28
  obtain ⟨a42, b42, ta42, tb42, h42, fa42, fb42⟩ :=
    runBlock35 rest bounds c s s a35 b35 h35 fa35 fb35
  rw [← StageSources.original_source, ← StageSources.candidate_source, original_blocks, candidate_blocks]
  refine ⟨a42, b42, ?_, ?_, h42 written41 (by simp [active42]), fa42, fb42⟩
  · simpa only [List.append_assoc] using
      ta9.concat (ta13.concat (ta18.concat (ta21.concat (ta28.concat (ta35.concat ta42)))))
  · simpa only [List.append_assoc] using
      tb9.concat (tb13.concat (tb18.concat (tb21.concat (tb28.concat (tb35.concat tb42)))))

#axiomsClean original_blocks
#axiomsClean candidate_blocks
#axiomsClean executeAll

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_aux_dx.DensePrefix
