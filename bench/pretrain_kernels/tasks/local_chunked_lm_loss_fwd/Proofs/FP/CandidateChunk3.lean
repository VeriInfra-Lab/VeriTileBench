import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate48MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate49Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate49Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate50Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate50Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate51Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate52Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate52Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate53Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate53Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate54Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate54Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate55Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate55Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate56Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate56Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate57Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate57Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate58Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate58Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate59Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate59Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate60Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate60Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate61Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate61ScalarWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate62Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate62ScalarWords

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

theorem candidate_chunk3 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (acc : FP.Value .fp32)
    (input : Entire s "input0" (bf plus16)) (scaled : Entire s "candidate_vmul" (bf plus16)) (label : Entire s "parameter1" (signed 0)) (selected : Filled s "candidate_vto_copy" 320 (f32 one32)) (previous : s.mem "candidate_vadd_2" 0=f32 (acc)) :
    ∃ t, Trace (model rest) b (candidate48.surfaceBody ++ candidate49.surfaceBody ++ candidate50.surfaceBody ++ candidate51.surfaceBody ++ candidate52.surfaceBody ++ candidate53.surfaceBody ++ candidate54.surfaceBody ++ candidate55.surfaceBody ++ candidate56.surfaceBody ++ candidate57.surfaceBody ++ candidate58.surfaceBody ++ candidate59.surfaceBody ++ candidate60.surfaceBody ++ candidate61.surfaceBody ++ candidate62.surfaceBody) s t ∧
      (t.mem "candidate_vadd_3" 0=f32 (FP.add .ieeeValue acc chunk32)) ∧
      (∀ (r : RegionName) i, r ∉ (["candidate_vmm_3", "candidate_vto_copy_4", "candidate_vmax_4_value", "candidate_vmax_4_index", "candidate_vsub_9", "candidate_vexp_3", "candidate_vsum_7", "candidate_vlog_3", "candidate_vgather_3", "candidate_vsub_10", "candidate_vsub_11", "candidate_vneg_3", "candidate_vmul_4", "candidate_vsum_8", "candidate_vadd_3"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s48,t48,f48,w48⟩ := execute_candidate48_matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_3" 32768 (by decide))
  obtain ⟨s49,t49⟩ := stepCandidate49 rest b fit s48
  have ran49 : s49=(runCandidate49 rest 32768 s48).val :=
    resultOfRun t49 (by rw [←widthCandidate49_exact]; exact (runCandidate49 rest 32768 s48).property)
  have w49 : Filled s49 "candidate_vto_copy_4" 32768 (f32 zero32) := by
    rw [ran49]
    exact observe_candidate49 rest 32768 s48 (by decide) w48
  obtain ⟨s50,t50⟩ := stepCandidate50 rest b fit s49
  have ran50 : s50=(runCandidate50 rest 32 s49).val :=
    resultOfRun t50 (by rw [←widthCandidate50_exact]; exact (runCandidate50 rest 32 s49).property)
  have w50 : Filled s50 "candidate_vmax_4_value" 32 (f32 zero32) := by
    rw [ran50]
    exact observe_candidate50 rest 32 s49 (by decide) w49
  obtain ⟨s51,t51⟩ := stepCandidate51 rest b fit s50
  have w49_at52 : Filled s51 "candidate_vto_copy_4" 32768 (f32 zero32) := by
    intro j inside
    rw [t51.frame "candidate_vto_copy_4" j (Or.inl (by decide)), t50.frame "candidate_vto_copy_4" j (Or.inl (by decide))]
    exact w49 j inside
  have w50_at52 : Filled s51 "candidate_vmax_4_value" 32 (f32 zero32) := by
    intro j inside
    rw [t51.frame "candidate_vmax_4_value" j (Or.inl (by decide))]
    exact w50 j inside
  obtain ⟨s52,t52⟩ := stepCandidate52 rest b fit s51
  have ran52 : s52=(runCandidate52 rest 32768 s51).val :=
    resultOfRun t52 (by rw [←widthCandidate52_exact]; exact (runCandidate52 rest 32768 s51).property)
  have w52 : Filled s52 "candidate_vsub_9" 32768 (f32 zero32) := by
    rw [ran52]
    exact observe_candidate52 rest 32768 s51 (by decide) w49_at52 w50_at52
  obtain ⟨s53,t53⟩ := stepCandidate53 rest b fit s52
  have ran53 : s53=(runCandidate53 rest 32768 s52).val :=
    resultOfRun t53 (by rw [←widthCandidate53_exact]; exact (runCandidate53 rest 32768 s52).property)
  have w53 : Filled s53 "candidate_vexp_3" 32768 (f32 one32) := by
    rw [ran53]
    exact observe_candidate53 rest 32768 s52 (by decide) w52
  obtain ⟨s54,t54⟩ := stepCandidate54 rest b fit s53
  have ran54 : s54=(runCandidate54 rest 32 s53).val :=
    resultOfRun t54 (by rw [←widthCandidate54_exact]; exact (runCandidate54 rest 32 s53).property)
  have w54 : Filled s54 "candidate_vsum_7" 32 (f32 vocabSize) := by
    rw [ran54]
    exact observe_candidate54 rest 32 s53 (by decide) w53
  obtain ⟨s55,t55⟩ := stepCandidate55 rest b fit s54
  have ran55 : s55=(runCandidate55 rest 32 s54).val :=
    resultOfRun t55 (by rw [←widthCandidate55_exact]; exact (runCandidate55 rest 32 s54).property)
  have w55 : Filled s55 "candidate_vlog_3" 32 (f32 logVocab) := by
    rw [ran55]
    exact observe_candidate55 rest 32 s54 (by decide) w54
  have w49_at52_at56 : Filled s55 "candidate_vto_copy_4" 32768 (f32 zero32) := by
    intro j inside
    rw [t55.frame "candidate_vto_copy_4" j (Or.inl (by decide)), t54.frame "candidate_vto_copy_4" j (Or.inl (by decide)), t53.frame "candidate_vto_copy_4" j (Or.inl (by decide)), t52.frame "candidate_vto_copy_4" j (Or.inl (by decide))]
    exact w49_at52 j inside
  have label_at56 : Entire s55 "parameter1" (signed 0) := by
    intro j
    rw [t55.frame "parameter1" j (Or.inl (by decide)), t54.frame "parameter1" j (Or.inl (by decide)), t53.frame "parameter1" j (Or.inl (by decide)), t52.frame "parameter1" j (Or.inl (by decide)), t51.frame "parameter1" j (Or.inl (by decide)), t50.frame "parameter1" j (Or.inl (by decide)), t49.frame "parameter1" j (Or.inl (by decide)), f48 "parameter1" j (by decide)]
    exact label j
  obtain ⟨s56,t56⟩ := stepCandidate56 rest b fit s55
  have ran56 : s56=(runCandidate56 rest 32 s55).val :=
    resultOfRun t56 (by rw [←widthCandidate56_exact]; exact (runCandidate56 rest 32 s55).property)
  have w56 : Filled s56 "candidate_vgather_3" 32 (f32 zero32) := by
    rw [ran56]
    exact observe_candidate56 rest 32 s55 (by decide) w49_at52_at56 label_at56
  have w50_at52_at57 : Filled s56 "candidate_vmax_4_value" 32 (f32 zero32) := by
    intro j inside
    rw [t56.frame "candidate_vmax_4_value" j (Or.inl (by decide)), t55.frame "candidate_vmax_4_value" j (Or.inl (by decide)), t54.frame "candidate_vmax_4_value" j (Or.inl (by decide)), t53.frame "candidate_vmax_4_value" j (Or.inl (by decide)), t52.frame "candidate_vmax_4_value" j (Or.inl (by decide))]
    exact w50_at52 j inside
  obtain ⟨s57,t57⟩ := stepCandidate57 rest b fit s56
  have ran57 : s57=(runCandidate57 rest 32 s56).val :=
    resultOfRun t57 (by rw [←widthCandidate57_exact]; exact (runCandidate57 rest 32 s56).property)
  have w57 : Filled s57 "candidate_vsub_10" 32 (f32 zero32) := by
    rw [ran57]
    exact observe_candidate57 rest 32 s56 (by decide) w56 w50_at52_at57
  have w55_at58 : Filled s57 "candidate_vlog_3" 32 (f32 logVocab) := by
    intro j inside
    rw [t57.frame "candidate_vlog_3" j (Or.inl (by decide)), t56.frame "candidate_vlog_3" j (Or.inl (by decide))]
    exact w55 j inside
  obtain ⟨s58,t58⟩ := stepCandidate58 rest b fit s57
  have ran58 : s58=(runCandidate58 rest 32 s57).val :=
    resultOfRun t58 (by rw [←widthCandidate58_exact]; exact (runCandidate58 rest 32 s57).property)
  have w58 : Filled s58 "candidate_vsub_11" 32 (f32 negativeLog) := by
    rw [ran58]
    exact observe_candidate58 rest 32 s57 (by decide) w57 w55_at58
  obtain ⟨s59,t59⟩ := stepCandidate59 rest b fit s58
  have ran59 : s59=(runCandidate59 rest 32 s58).val :=
    resultOfRun t59 (by rw [←widthCandidate59_exact]; exact (runCandidate59 rest 32 s58).property)
  have w59 : Filled s59 "candidate_vneg_3" 32 (f32 logVocab) := by
    rw [ran59]
    exact observe_candidate59 rest 32 s58 (by decide) w58
  have selected_at60 : Filled s59 "candidate_vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t59.frame "candidate_vto_copy" j (Or.inl (by decide)), t58.frame "candidate_vto_copy" j (Or.inl (by decide)), t57.frame "candidate_vto_copy" j (Or.inl (by decide)), t56.frame "candidate_vto_copy" j (Or.inl (by decide)), t55.frame "candidate_vto_copy" j (Or.inl (by decide)), t54.frame "candidate_vto_copy" j (Or.inl (by decide)), t53.frame "candidate_vto_copy" j (Or.inl (by decide)), t52.frame "candidate_vto_copy" j (Or.inl (by decide)), t51.frame "candidate_vto_copy" j (Or.inl (by decide)), t50.frame "candidate_vto_copy" j (Or.inl (by decide)), t49.frame "candidate_vto_copy" j (Or.inl (by decide)), f48 "candidate_vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s60,t60⟩ := stepCandidate60 rest b fit s59
  have ran60 : s60=(runCandidate60 rest 32 s59).val :=
    resultOfRun t60 (by rw [←widthCandidate60_exact]; exact (runCandidate60 rest 32 s59).property)
  have w60 : Filled s60 "candidate_vmul_4" 32 (f32 logVocab) := by
    rw [ran60]
    exact observe_candidate60 rest 32 s59 (by decide) w59 selected_at60
  obtain ⟨s61,t61⟩ := stepCandidate61 rest b fit s60
  have ran61 : s61=(runCandidate61 rest 1 s60).val :=
    resultOfRun t61 (by rw [←widthCandidate61_exact]; exact (runCandidate61 rest 1 s60).property)
  have w61 : s61.mem "candidate_vsum_8" 0=f32 (chunk32) := by
    rw [ran61]
    exact observe_candidate61 rest s60 w60
  have previous_at62 : s61.mem "candidate_vadd_2" 0=f32 (acc) := by
    rw [t61.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t60.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t59.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t58.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t57.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t56.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t55.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t54.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t53.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t52.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t51.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t50.frame "candidate_vadd_2" 0 (Or.inl (by decide)), t49.frame "candidate_vadd_2" 0 (Or.inl (by decide)), f48 "candidate_vadd_2" 0 (by decide)]
    exact previous
  obtain ⟨s62,t62⟩ := stepCandidate62 rest b fit s61
  have ran62 : s62=(runCandidate62 rest 1 s61).val :=
    resultOfRun t62 (by rw [←widthCandidate62_exact]; exact (runCandidate62 rest 1 s61).property)
  have w62 : s62.mem "candidate_vadd_3" 0=f32 (FP.add .ieeeValue acc chunk32) := by
    rw [ran62]
    exact observe_candidate62 rest s61 acc chunk32 previous_at62 w61
  refine ⟨s62,t48.concat (t49.trace.concat (t50.trace.concat (t51.trace.concat (t52.trace.concat (t53.trace.concat (t54.trace.concat (t55.trace.concat (t56.trace.concat (t57.trace.concat (t58.trace.concat (t59.trace.concat (t60.trace.concat (t61.trace.concat (t62.trace)))))))))))))),w62,?_⟩
  · intro r i outside
    have avoid48 : r ≠ "candidate_vmm_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid49 : r ≠ "candidate_vto_copy_4" := by intro equal; apply outside; rw [equal]; simp
    have avoid50 : r ≠ "candidate_vmax_4_value" := by intro equal; apply outside; rw [equal]; simp
    have avoid51 : r ≠ "candidate_vmax_4_index" := by intro equal; apply outside; rw [equal]; simp
    have avoid52 : r ≠ "candidate_vsub_9" := by intro equal; apply outside; rw [equal]; simp
    have avoid53 : r ≠ "candidate_vexp_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid54 : r ≠ "candidate_vsum_7" := by intro equal; apply outside; rw [equal]; simp
    have avoid55 : r ≠ "candidate_vlog_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid56 : r ≠ "candidate_vgather_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid57 : r ≠ "candidate_vsub_10" := by intro equal; apply outside; rw [equal]; simp
    have avoid58 : r ≠ "candidate_vsub_11" := by intro equal; apply outside; rw [equal]; simp
    have avoid59 : r ≠ "candidate_vneg_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid60 : r ≠ "candidate_vmul_4" := by intro equal; apply outside; rw [equal]; simp
    have avoid61 : r ≠ "candidate_vsum_8" := by intro equal; apply outside; rw [equal]; simp
    have avoid62 : r ≠ "candidate_vadd_3" := by intro equal; apply outside; rw [equal]; simp
    rw [t62.frame r i (Or.inl avoid62),
      t61.frame r i (Or.inl avoid61),
      t60.frame r i (Or.inl avoid60),
      t59.frame r i (Or.inl avoid59),
      t58.frame r i (Or.inl avoid58),
      t57.frame r i (Or.inl avoid57),
      t56.frame r i (Or.inl avoid56),
      t55.frame r i (Or.inl avoid55),
      t54.frame r i (Or.inl avoid54),
      t53.frame r i (Or.inl avoid53),
      t52.frame r i (Or.inl avoid52),
      t51.frame r i (Or.inl avoid51),
      t50.frame r i (Or.inl avoid50),
      t49.frame r i (Or.inl avoid49),
      f48 r i avoid48]

#axiomsClean candidate_chunk3

end
end VeriTile.Triton.FP.ChunkedLM
