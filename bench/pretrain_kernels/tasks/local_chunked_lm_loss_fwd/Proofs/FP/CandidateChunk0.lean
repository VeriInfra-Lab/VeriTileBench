import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate3MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate4Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate4Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate5Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate5Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate6Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate7Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate7Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate8Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate8Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate9Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate9Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate10Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate10Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate11Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate11Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate12Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate12Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate13Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate13Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate14Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate14Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate15Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate15Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate16Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate16ScalarWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate17Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate17ScalarWords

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

theorem candidate_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)
    (input : Entire s "input0" (bf plus16)) (scaled : Entire s "candidate_vmul" (bf plus16)) (label : Entire s "parameter1" (signed 0)) (selected : Filled s "candidate_vto_copy" 320 (f32 one32)) :
    ∃ t, Trace (model rest) b (candidate3.surfaceBody ++ candidate4.surfaceBody ++ candidate5.surfaceBody ++ candidate6.surfaceBody ++ candidate7.surfaceBody ++ candidate8.surfaceBody ++ candidate9.surfaceBody ++ candidate10.surfaceBody ++ candidate11.surfaceBody ++ candidate12.surfaceBody ++ candidate13.surfaceBody ++ candidate14.surfaceBody ++ candidate15.surfaceBody ++ candidate16.surfaceBody ++ candidate17.surfaceBody) s t ∧
      (t.mem "candidate_vadd" 0=f32 (chunk96)) ∧
      (∀ (r : RegionName) i, r ∉ (["candidate_vmm", "candidate_vto_copy_1", "candidate_vmax_1_value", "candidate_vmax_1_index", "candidate_vsub", "candidate_vexp", "candidate_vsum_1", "candidate_vlog", "candidate_vgather", "candidate_vsub_1", "candidate_vsub_2", "candidate_vneg", "candidate_vmul_1", "candidate_vsum_2", "candidate_vadd"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s3,t3,f3,w3⟩ := execute_candidate3_matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm" 98304 (by decide))
  obtain ⟨s4,t4⟩ := stepCandidate4 rest b fit s3
  have ran4 : s4=(runCandidate4 rest 98304 s3).val :=
    resultOfRun t4 (by rw [←widthCandidate4_exact]; exact (runCandidate4 rest 98304 s3).property)
  have w4 : Filled s4 "candidate_vto_copy_1" 98304 (f32 zero32) := by
    rw [ran4]
    exact observe_candidate4 rest 98304 s3 (by decide) w3
  obtain ⟨s5,t5⟩ := stepCandidate5 rest b fit s4
  have ran5 : s5=(runCandidate5 rest 96 s4).val :=
    resultOfRun t5 (by rw [←widthCandidate5_exact]; exact (runCandidate5 rest 96 s4).property)
  have w5 : Filled s5 "candidate_vmax_1_value" 96 (f32 zero32) := by
    rw [ran5]
    exact observe_candidate5 rest 96 s4 (by decide) w4
  obtain ⟨s6,t6⟩ := stepCandidate6 rest b fit s5
  have w4_at7 : Filled s6 "candidate_vto_copy_1" 98304 (f32 zero32) := by
    intro j inside
    rw [t6.frame "candidate_vto_copy_1" j (Or.inl (by decide)), t5.frame "candidate_vto_copy_1" j (Or.inl (by decide))]
    exact w4 j inside
  have w5_at7 : Filled s6 "candidate_vmax_1_value" 96 (f32 zero32) := by
    intro j inside
    rw [t6.frame "candidate_vmax_1_value" j (Or.inl (by decide))]
    exact w5 j inside
  obtain ⟨s7,t7⟩ := stepCandidate7 rest b fit s6
  have ran7 : s7=(runCandidate7 rest 98304 s6).val :=
    resultOfRun t7 (by rw [←widthCandidate7_exact]; exact (runCandidate7 rest 98304 s6).property)
  have w7 : Filled s7 "candidate_vsub" 98304 (f32 zero32) := by
    rw [ran7]
    exact observe_candidate7 rest 98304 s6 (by decide) w4_at7 w5_at7
  obtain ⟨s8,t8⟩ := stepCandidate8 rest b fit s7
  have ran8 : s8=(runCandidate8 rest 98304 s7).val :=
    resultOfRun t8 (by rw [←widthCandidate8_exact]; exact (runCandidate8 rest 98304 s7).property)
  have w8 : Filled s8 "candidate_vexp" 98304 (f32 one32) := by
    rw [ran8]
    exact observe_candidate8 rest 98304 s7 (by decide) w7
  obtain ⟨s9,t9⟩ := stepCandidate9 rest b fit s8
  have ran9 : s9=(runCandidate9 rest 96 s8).val :=
    resultOfRun t9 (by rw [←widthCandidate9_exact]; exact (runCandidate9 rest 96 s8).property)
  have w9 : Filled s9 "candidate_vsum_1" 96 (f32 vocabSize) := by
    rw [ran9]
    exact observe_candidate9 rest 96 s8 (by decide) w8
  obtain ⟨s10,t10⟩ := stepCandidate10 rest b fit s9
  have ran10 : s10=(runCandidate10 rest 96 s9).val :=
    resultOfRun t10 (by rw [←widthCandidate10_exact]; exact (runCandidate10 rest 96 s9).property)
  have w10 : Filled s10 "candidate_vlog" 96 (f32 logVocab) := by
    rw [ran10]
    exact observe_candidate10 rest 96 s9 (by decide) w9
  have w4_at7_at11 : Filled s10 "candidate_vto_copy_1" 98304 (f32 zero32) := by
    intro j inside
    rw [t10.frame "candidate_vto_copy_1" j (Or.inl (by decide)), t9.frame "candidate_vto_copy_1" j (Or.inl (by decide)), t8.frame "candidate_vto_copy_1" j (Or.inl (by decide)), t7.frame "candidate_vto_copy_1" j (Or.inl (by decide))]
    exact w4_at7 j inside
  have label_at11 : Entire s10 "parameter1" (signed 0) := by
    intro j
    rw [t10.frame "parameter1" j (Or.inl (by decide)), t9.frame "parameter1" j (Or.inl (by decide)), t8.frame "parameter1" j (Or.inl (by decide)), t7.frame "parameter1" j (Or.inl (by decide)), t6.frame "parameter1" j (Or.inl (by decide)), t5.frame "parameter1" j (Or.inl (by decide)), t4.frame "parameter1" j (Or.inl (by decide)), f3 "parameter1" j (by decide)]
    exact label j
  obtain ⟨s11,t11⟩ := stepCandidate11 rest b fit s10
  have ran11 : s11=(runCandidate11 rest 96 s10).val :=
    resultOfRun t11 (by rw [←widthCandidate11_exact]; exact (runCandidate11 rest 96 s10).property)
  have w11 : Filled s11 "candidate_vgather" 96 (f32 zero32) := by
    rw [ran11]
    exact observe_candidate11 rest 96 s10 (by decide) w4_at7_at11 label_at11
  have w5_at7_at12 : Filled s11 "candidate_vmax_1_value" 96 (f32 zero32) := by
    intro j inside
    rw [t11.frame "candidate_vmax_1_value" j (Or.inl (by decide)), t10.frame "candidate_vmax_1_value" j (Or.inl (by decide)), t9.frame "candidate_vmax_1_value" j (Or.inl (by decide)), t8.frame "candidate_vmax_1_value" j (Or.inl (by decide)), t7.frame "candidate_vmax_1_value" j (Or.inl (by decide))]
    exact w5_at7 j inside
  obtain ⟨s12,t12⟩ := stepCandidate12 rest b fit s11
  have ran12 : s12=(runCandidate12 rest 96 s11).val :=
    resultOfRun t12 (by rw [←widthCandidate12_exact]; exact (runCandidate12 rest 96 s11).property)
  have w12 : Filled s12 "candidate_vsub_1" 96 (f32 zero32) := by
    rw [ran12]
    exact observe_candidate12 rest 96 s11 (by decide) w11 w5_at7_at12
  have w10_at13 : Filled s12 "candidate_vlog" 96 (f32 logVocab) := by
    intro j inside
    rw [t12.frame "candidate_vlog" j (Or.inl (by decide)), t11.frame "candidate_vlog" j (Or.inl (by decide))]
    exact w10 j inside
  obtain ⟨s13,t13⟩ := stepCandidate13 rest b fit s12
  have ran13 : s13=(runCandidate13 rest 96 s12).val :=
    resultOfRun t13 (by rw [←widthCandidate13_exact]; exact (runCandidate13 rest 96 s12).property)
  have w13 : Filled s13 "candidate_vsub_2" 96 (f32 negativeLog) := by
    rw [ran13]
    exact observe_candidate13 rest 96 s12 (by decide) w12 w10_at13
  obtain ⟨s14,t14⟩ := stepCandidate14 rest b fit s13
  have ran14 : s14=(runCandidate14 rest 96 s13).val :=
    resultOfRun t14 (by rw [←widthCandidate14_exact]; exact (runCandidate14 rest 96 s13).property)
  have w14 : Filled s14 "candidate_vneg" 96 (f32 logVocab) := by
    rw [ran14]
    exact observe_candidate14 rest 96 s13 (by decide) w13
  have selected_at15 : Filled s14 "candidate_vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t14.frame "candidate_vto_copy" j (Or.inl (by decide)), t13.frame "candidate_vto_copy" j (Or.inl (by decide)), t12.frame "candidate_vto_copy" j (Or.inl (by decide)), t11.frame "candidate_vto_copy" j (Or.inl (by decide)), t10.frame "candidate_vto_copy" j (Or.inl (by decide)), t9.frame "candidate_vto_copy" j (Or.inl (by decide)), t8.frame "candidate_vto_copy" j (Or.inl (by decide)), t7.frame "candidate_vto_copy" j (Or.inl (by decide)), t6.frame "candidate_vto_copy" j (Or.inl (by decide)), t5.frame "candidate_vto_copy" j (Or.inl (by decide)), t4.frame "candidate_vto_copy" j (Or.inl (by decide)), f3 "candidate_vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s15,t15⟩ := stepCandidate15 rest b fit s14
  have ran15 : s15=(runCandidate15 rest 96 s14).val :=
    resultOfRun t15 (by rw [←widthCandidate15_exact]; exact (runCandidate15 rest 96 s14).property)
  have w15 : Filled s15 "candidate_vmul_1" 96 (f32 logVocab) := by
    rw [ran15]
    exact observe_candidate15 rest 96 s14 (by decide) w14 selected_at15
  obtain ⟨s16,t16⟩ := stepCandidate16 rest b fit s15
  have ran16 : s16=(runCandidate16 rest 1 s15).val :=
    resultOfRun t16 (by rw [←widthCandidate16_exact]; exact (runCandidate16 rest 1 s15).property)
  have w16 : s16.mem "candidate_vsum_2" 0=f32 (chunk96) := by
    rw [ran16]
    exact observe_candidate16 rest s15 w15
  obtain ⟨s17,t17⟩ := stepCandidate17 rest b fit s16
  have ran17 : s17=(runCandidate17 rest 1 s16).val :=
    resultOfRun t17 (by rw [←widthCandidate17_exact]; exact (runCandidate17 rest 1 s16).property)
  have w17 : s17.mem "candidate_vadd" 0=f32 (chunk96) := by
    rw [ran17]
    exact observe_candidate17 rest s16 w16
  refine ⟨s17,t3.concat (t4.trace.concat (t5.trace.concat (t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat (t11.trace.concat (t12.trace.concat (t13.trace.concat (t14.trace.concat (t15.trace.concat (t16.trace.concat (t17.trace)))))))))))))),w17,?_⟩
  · intro r i outside
    have avoid3 : r ≠ "candidate_vmm" := by intro equal; apply outside; rw [equal]; simp
    have avoid4 : r ≠ "candidate_vto_copy_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid5 : r ≠ "candidate_vmax_1_value" := by intro equal; apply outside; rw [equal]; simp
    have avoid6 : r ≠ "candidate_vmax_1_index" := by intro equal; apply outside; rw [equal]; simp
    have avoid7 : r ≠ "candidate_vsub" := by intro equal; apply outside; rw [equal]; simp
    have avoid8 : r ≠ "candidate_vexp" := by intro equal; apply outside; rw [equal]; simp
    have avoid9 : r ≠ "candidate_vsum_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid10 : r ≠ "candidate_vlog" := by intro equal; apply outside; rw [equal]; simp
    have avoid11 : r ≠ "candidate_vgather" := by intro equal; apply outside; rw [equal]; simp
    have avoid12 : r ≠ "candidate_vsub_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid13 : r ≠ "candidate_vsub_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid14 : r ≠ "candidate_vneg" := by intro equal; apply outside; rw [equal]; simp
    have avoid15 : r ≠ "candidate_vmul_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid16 : r ≠ "candidate_vsum_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid17 : r ≠ "candidate_vadd" := by intro equal; apply outside; rw [equal]; simp
    rw [t17.frame r i (Or.inl avoid17),
      t16.frame r i (Or.inl avoid16),
      t15.frame r i (Or.inl avoid15),
      t14.frame r i (Or.inl avoid14),
      t13.frame r i (Or.inl avoid13),
      t12.frame r i (Or.inl avoid12),
      t11.frame r i (Or.inl avoid11),
      t10.frame r i (Or.inl avoid10),
      t9.frame r i (Or.inl avoid9),
      t8.frame r i (Or.inl avoid8),
      t7.frame r i (Or.inl avoid7),
      t6.frame r i (Or.inl avoid6),
      t5.frame r i (Or.inl avoid5),
      t4.frame r i (Or.inl avoid4),
      f3 r i avoid3]

#axiomsClean candidate_chunk0

end
end VeriTile.Triton.FP.ChunkedLM
