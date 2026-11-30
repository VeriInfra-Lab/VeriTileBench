import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate18MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate19Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate19Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate20Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate20Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate21Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate22Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate22Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate23Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate23Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate24Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate24Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate25Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate25Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate26Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate26Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate27Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate27Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate28Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate28Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate29Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate29Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate30Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate30Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate31Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate31ScalarWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate32Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate32ScalarWords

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

theorem candidate_chunk1 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (acc : FP.Value .fp32)
    (input : Entire s "input0" (bf plus16)) (scaled : Entire s "candidate_vmul" (bf plus16)) (label : Entire s "parameter1" (signed 0)) (selected : Filled s "candidate_vto_copy" 320 (f32 one32)) (previous : s.mem "candidate_vadd" 0=f32 (acc)) :
    ∃ t, Trace (model rest) b (candidate18.surfaceBody ++ candidate19.surfaceBody ++ candidate20.surfaceBody ++ candidate21.surfaceBody ++ candidate22.surfaceBody ++ candidate23.surfaceBody ++ candidate24.surfaceBody ++ candidate25.surfaceBody ++ candidate26.surfaceBody ++ candidate27.surfaceBody ++ candidate28.surfaceBody ++ candidate29.surfaceBody ++ candidate30.surfaceBody ++ candidate31.surfaceBody ++ candidate32.surfaceBody) s t ∧
      (t.mem "candidate_vadd_1" 0=f32 (FP.add .ieeeValue acc chunk96)) ∧
      (∀ (r : RegionName) i, r ∉ (["candidate_vmm_1", "candidate_vto_copy_2", "candidate_vmax_2_value", "candidate_vmax_2_index", "candidate_vsub_3", "candidate_vexp_1", "candidate_vsum_3", "candidate_vlog_1", "candidate_vgather_1", "candidate_vsub_4", "candidate_vsub_5", "candidate_vneg_1", "candidate_vmul_2", "candidate_vsum_4", "candidate_vadd_1"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s18,t18,f18,w18⟩ := execute_candidate18_matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_1" 98304 (by decide))
  obtain ⟨s19,t19⟩ := stepCandidate19 rest b fit s18
  have ran19 : s19=(runCandidate19 rest 98304 s18).val :=
    resultOfRun t19 (by rw [←widthCandidate19_exact]; exact (runCandidate19 rest 98304 s18).property)
  have w19 : Filled s19 "candidate_vto_copy_2" 98304 (f32 zero32) := by
    rw [ran19]
    exact observe_candidate19 rest 98304 s18 (by decide) w18
  obtain ⟨s20,t20⟩ := stepCandidate20 rest b fit s19
  have ran20 : s20=(runCandidate20 rest 96 s19).val :=
    resultOfRun t20 (by rw [←widthCandidate20_exact]; exact (runCandidate20 rest 96 s19).property)
  have w20 : Filled s20 "candidate_vmax_2_value" 96 (f32 zero32) := by
    rw [ran20]
    exact observe_candidate20 rest 96 s19 (by decide) w19
  obtain ⟨s21,t21⟩ := stepCandidate21 rest b fit s20
  have w19_at22 : Filled s21 "candidate_vto_copy_2" 98304 (f32 zero32) := by
    intro j inside
    rw [t21.frame "candidate_vto_copy_2" j (Or.inl (by decide)), t20.frame "candidate_vto_copy_2" j (Or.inl (by decide))]
    exact w19 j inside
  have w20_at22 : Filled s21 "candidate_vmax_2_value" 96 (f32 zero32) := by
    intro j inside
    rw [t21.frame "candidate_vmax_2_value" j (Or.inl (by decide))]
    exact w20 j inside
  obtain ⟨s22,t22⟩ := stepCandidate22 rest b fit s21
  have ran22 : s22=(runCandidate22 rest 98304 s21).val :=
    resultOfRun t22 (by rw [←widthCandidate22_exact]; exact (runCandidate22 rest 98304 s21).property)
  have w22 : Filled s22 "candidate_vsub_3" 98304 (f32 zero32) := by
    rw [ran22]
    exact observe_candidate22 rest 98304 s21 (by decide) w19_at22 w20_at22
  obtain ⟨s23,t23⟩ := stepCandidate23 rest b fit s22
  have ran23 : s23=(runCandidate23 rest 98304 s22).val :=
    resultOfRun t23 (by rw [←widthCandidate23_exact]; exact (runCandidate23 rest 98304 s22).property)
  have w23 : Filled s23 "candidate_vexp_1" 98304 (f32 one32) := by
    rw [ran23]
    exact observe_candidate23 rest 98304 s22 (by decide) w22
  obtain ⟨s24,t24⟩ := stepCandidate24 rest b fit s23
  have ran24 : s24=(runCandidate24 rest 96 s23).val :=
    resultOfRun t24 (by rw [←widthCandidate24_exact]; exact (runCandidate24 rest 96 s23).property)
  have w24 : Filled s24 "candidate_vsum_3" 96 (f32 vocabSize) := by
    rw [ran24]
    exact observe_candidate24 rest 96 s23 (by decide) w23
  obtain ⟨s25,t25⟩ := stepCandidate25 rest b fit s24
  have ran25 : s25=(runCandidate25 rest 96 s24).val :=
    resultOfRun t25 (by rw [←widthCandidate25_exact]; exact (runCandidate25 rest 96 s24).property)
  have w25 : Filled s25 "candidate_vlog_1" 96 (f32 logVocab) := by
    rw [ran25]
    exact observe_candidate25 rest 96 s24 (by decide) w24
  have w19_at22_at26 : Filled s25 "candidate_vto_copy_2" 98304 (f32 zero32) := by
    intro j inside
    rw [t25.frame "candidate_vto_copy_2" j (Or.inl (by decide)), t24.frame "candidate_vto_copy_2" j (Or.inl (by decide)), t23.frame "candidate_vto_copy_2" j (Or.inl (by decide)), t22.frame "candidate_vto_copy_2" j (Or.inl (by decide))]
    exact w19_at22 j inside
  have label_at26 : Entire s25 "parameter1" (signed 0) := by
    intro j
    rw [t25.frame "parameter1" j (Or.inl (by decide)), t24.frame "parameter1" j (Or.inl (by decide)), t23.frame "parameter1" j (Or.inl (by decide)), t22.frame "parameter1" j (Or.inl (by decide)), t21.frame "parameter1" j (Or.inl (by decide)), t20.frame "parameter1" j (Or.inl (by decide)), t19.frame "parameter1" j (Or.inl (by decide)), f18 "parameter1" j (by decide)]
    exact label j
  obtain ⟨s26,t26⟩ := stepCandidate26 rest b fit s25
  have ran26 : s26=(runCandidate26 rest 96 s25).val :=
    resultOfRun t26 (by rw [←widthCandidate26_exact]; exact (runCandidate26 rest 96 s25).property)
  have w26 : Filled s26 "candidate_vgather_1" 96 (f32 zero32) := by
    rw [ran26]
    exact observe_candidate26 rest 96 s25 (by decide) w19_at22_at26 label_at26
  have w20_at22_at27 : Filled s26 "candidate_vmax_2_value" 96 (f32 zero32) := by
    intro j inside
    rw [t26.frame "candidate_vmax_2_value" j (Or.inl (by decide)), t25.frame "candidate_vmax_2_value" j (Or.inl (by decide)), t24.frame "candidate_vmax_2_value" j (Or.inl (by decide)), t23.frame "candidate_vmax_2_value" j (Or.inl (by decide)), t22.frame "candidate_vmax_2_value" j (Or.inl (by decide))]
    exact w20_at22 j inside
  obtain ⟨s27,t27⟩ := stepCandidate27 rest b fit s26
  have ran27 : s27=(runCandidate27 rest 96 s26).val :=
    resultOfRun t27 (by rw [←widthCandidate27_exact]; exact (runCandidate27 rest 96 s26).property)
  have w27 : Filled s27 "candidate_vsub_4" 96 (f32 zero32) := by
    rw [ran27]
    exact observe_candidate27 rest 96 s26 (by decide) w26 w20_at22_at27
  have w25_at28 : Filled s27 "candidate_vlog_1" 96 (f32 logVocab) := by
    intro j inside
    rw [t27.frame "candidate_vlog_1" j (Or.inl (by decide)), t26.frame "candidate_vlog_1" j (Or.inl (by decide))]
    exact w25 j inside
  obtain ⟨s28,t28⟩ := stepCandidate28 rest b fit s27
  have ran28 : s28=(runCandidate28 rest 96 s27).val :=
    resultOfRun t28 (by rw [←widthCandidate28_exact]; exact (runCandidate28 rest 96 s27).property)
  have w28 : Filled s28 "candidate_vsub_5" 96 (f32 negativeLog) := by
    rw [ran28]
    exact observe_candidate28 rest 96 s27 (by decide) w27 w25_at28
  obtain ⟨s29,t29⟩ := stepCandidate29 rest b fit s28
  have ran29 : s29=(runCandidate29 rest 96 s28).val :=
    resultOfRun t29 (by rw [←widthCandidate29_exact]; exact (runCandidate29 rest 96 s28).property)
  have w29 : Filled s29 "candidate_vneg_1" 96 (f32 logVocab) := by
    rw [ran29]
    exact observe_candidate29 rest 96 s28 (by decide) w28
  have selected_at30 : Filled s29 "candidate_vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t29.frame "candidate_vto_copy" j (Or.inl (by decide)), t28.frame "candidate_vto_copy" j (Or.inl (by decide)), t27.frame "candidate_vto_copy" j (Or.inl (by decide)), t26.frame "candidate_vto_copy" j (Or.inl (by decide)), t25.frame "candidate_vto_copy" j (Or.inl (by decide)), t24.frame "candidate_vto_copy" j (Or.inl (by decide)), t23.frame "candidate_vto_copy" j (Or.inl (by decide)), t22.frame "candidate_vto_copy" j (Or.inl (by decide)), t21.frame "candidate_vto_copy" j (Or.inl (by decide)), t20.frame "candidate_vto_copy" j (Or.inl (by decide)), t19.frame "candidate_vto_copy" j (Or.inl (by decide)), f18 "candidate_vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s30,t30⟩ := stepCandidate30 rest b fit s29
  have ran30 : s30=(runCandidate30 rest 96 s29).val :=
    resultOfRun t30 (by rw [←widthCandidate30_exact]; exact (runCandidate30 rest 96 s29).property)
  have w30 : Filled s30 "candidate_vmul_2" 96 (f32 logVocab) := by
    rw [ran30]
    exact observe_candidate30 rest 96 s29 (by decide) w29 selected_at30
  obtain ⟨s31,t31⟩ := stepCandidate31 rest b fit s30
  have ran31 : s31=(runCandidate31 rest 1 s30).val :=
    resultOfRun t31 (by rw [←widthCandidate31_exact]; exact (runCandidate31 rest 1 s30).property)
  have w31 : s31.mem "candidate_vsum_4" 0=f32 (chunk96) := by
    rw [ran31]
    exact observe_candidate31 rest s30 w30
  have previous_at32 : s31.mem "candidate_vadd" 0=f32 (acc) := by
    rw [t31.frame "candidate_vadd" 0 (Or.inl (by decide)), t30.frame "candidate_vadd" 0 (Or.inl (by decide)), t29.frame "candidate_vadd" 0 (Or.inl (by decide)), t28.frame "candidate_vadd" 0 (Or.inl (by decide)), t27.frame "candidate_vadd" 0 (Or.inl (by decide)), t26.frame "candidate_vadd" 0 (Or.inl (by decide)), t25.frame "candidate_vadd" 0 (Or.inl (by decide)), t24.frame "candidate_vadd" 0 (Or.inl (by decide)), t23.frame "candidate_vadd" 0 (Or.inl (by decide)), t22.frame "candidate_vadd" 0 (Or.inl (by decide)), t21.frame "candidate_vadd" 0 (Or.inl (by decide)), t20.frame "candidate_vadd" 0 (Or.inl (by decide)), t19.frame "candidate_vadd" 0 (Or.inl (by decide)), f18 "candidate_vadd" 0 (by decide)]
    exact previous
  obtain ⟨s32,t32⟩ := stepCandidate32 rest b fit s31
  have ran32 : s32=(runCandidate32 rest 1 s31).val :=
    resultOfRun t32 (by rw [←widthCandidate32_exact]; exact (runCandidate32 rest 1 s31).property)
  have w32 : s32.mem "candidate_vadd_1" 0=f32 (FP.add .ieeeValue acc chunk96) := by
    rw [ran32]
    exact observe_candidate32 rest s31 acc chunk96 previous_at32 w31
  refine ⟨s32,t18.concat (t19.trace.concat (t20.trace.concat (t21.trace.concat (t22.trace.concat (t23.trace.concat (t24.trace.concat (t25.trace.concat (t26.trace.concat (t27.trace.concat (t28.trace.concat (t29.trace.concat (t30.trace.concat (t31.trace.concat (t32.trace)))))))))))))),w32,?_⟩
  · intro r i outside
    have avoid18 : r ≠ "candidate_vmm_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid19 : r ≠ "candidate_vto_copy_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid20 : r ≠ "candidate_vmax_2_value" := by intro equal; apply outside; rw [equal]; simp
    have avoid21 : r ≠ "candidate_vmax_2_index" := by intro equal; apply outside; rw [equal]; simp
    have avoid22 : r ≠ "candidate_vsub_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid23 : r ≠ "candidate_vexp_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid24 : r ≠ "candidate_vsum_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid25 : r ≠ "candidate_vlog_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid26 : r ≠ "candidate_vgather_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid27 : r ≠ "candidate_vsub_4" := by intro equal; apply outside; rw [equal]; simp
    have avoid28 : r ≠ "candidate_vsub_5" := by intro equal; apply outside; rw [equal]; simp
    have avoid29 : r ≠ "candidate_vneg_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid30 : r ≠ "candidate_vmul_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid31 : r ≠ "candidate_vsum_4" := by intro equal; apply outside; rw [equal]; simp
    have avoid32 : r ≠ "candidate_vadd_1" := by intro equal; apply outside; rw [equal]; simp
    rw [t32.frame r i (Or.inl avoid32),
      t31.frame r i (Or.inl avoid31),
      t30.frame r i (Or.inl avoid30),
      t29.frame r i (Or.inl avoid29),
      t28.frame r i (Or.inl avoid28),
      t27.frame r i (Or.inl avoid27),
      t26.frame r i (Or.inl avoid26),
      t25.frame r i (Or.inl avoid25),
      t24.frame r i (Or.inl avoid24),
      t23.frame r i (Or.inl avoid23),
      t22.frame r i (Or.inl avoid22),
      t21.frame r i (Or.inl avoid21),
      t20.frame r i (Or.inl avoid20),
      t19.frame r i (Or.inl avoid19),
      f18 r i avoid18]

#axiomsClean candidate_chunk1

end
end VeriTile.Triton.FP.ChunkedLM
