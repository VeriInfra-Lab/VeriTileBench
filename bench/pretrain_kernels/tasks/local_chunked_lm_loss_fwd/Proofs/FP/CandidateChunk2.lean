import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate33MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate34Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate34Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate35Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate35Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate36Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate37Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate37Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate38Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate38Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate39Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate39Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate40Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate40Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate41Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate41Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate42Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate42Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate43Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate43Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate44Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate44Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate45Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate45Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate46Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate46ScalarWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate47Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Candidate47ScalarWords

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

theorem candidate_chunk2 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word) (acc : FP.Value .fp32)
    (input : Entire s "input0" (bf plus16)) (scaled : Entire s "candidate_vmul" (bf plus16)) (label : Entire s "parameter1" (signed 0)) (selected : Filled s "candidate_vto_copy" 320 (f32 one32)) (previous : s.mem "candidate_vadd_1" 0=f32 (acc)) :
    ∃ t, Trace (model rest) b (candidate33.surfaceBody ++ candidate34.surfaceBody ++ candidate35.surfaceBody ++ candidate36.surfaceBody ++ candidate37.surfaceBody ++ candidate38.surfaceBody ++ candidate39.surfaceBody ++ candidate40.surfaceBody ++ candidate41.surfaceBody ++ candidate42.surfaceBody ++ candidate43.surfaceBody ++ candidate44.surfaceBody ++ candidate45.surfaceBody ++ candidate46.surfaceBody ++ candidate47.surfaceBody) s t ∧
      (t.mem "candidate_vadd_2" 0=f32 (FP.add .ieeeValue acc chunk96)) ∧
      (∀ (r : RegionName) i, r ∉ (["candidate_vmm_2", "candidate_vto_copy_3", "candidate_vmax_3_value", "candidate_vmax_3_index", "candidate_vsub_6", "candidate_vexp_2", "candidate_vsum_5", "candidate_vlog_2", "candidate_vgather_2", "candidate_vsub_7", "candidate_vsub_8", "candidate_vneg_2", "candidate_vmul_3", "candidate_vsum_6", "candidate_vadd_2"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s33,t33,f33,w33⟩ := execute_candidate33_matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "candidate_vmul" 65536 (by decide)) (fit "candidate_vmm_2" 98304 (by decide))
  obtain ⟨s34,t34⟩ := stepCandidate34 rest b fit s33
  have ran34 : s34=(runCandidate34 rest 98304 s33).val :=
    resultOfRun t34 (by rw [←widthCandidate34_exact]; exact (runCandidate34 rest 98304 s33).property)
  have w34 : Filled s34 "candidate_vto_copy_3" 98304 (f32 zero32) := by
    rw [ran34]
    exact observe_candidate34 rest 98304 s33 (by decide) w33
  obtain ⟨s35,t35⟩ := stepCandidate35 rest b fit s34
  have ran35 : s35=(runCandidate35 rest 96 s34).val :=
    resultOfRun t35 (by rw [←widthCandidate35_exact]; exact (runCandidate35 rest 96 s34).property)
  have w35 : Filled s35 "candidate_vmax_3_value" 96 (f32 zero32) := by
    rw [ran35]
    exact observe_candidate35 rest 96 s34 (by decide) w34
  obtain ⟨s36,t36⟩ := stepCandidate36 rest b fit s35
  have w34_at37 : Filled s36 "candidate_vto_copy_3" 98304 (f32 zero32) := by
    intro j inside
    rw [t36.frame "candidate_vto_copy_3" j (Or.inl (by decide)), t35.frame "candidate_vto_copy_3" j (Or.inl (by decide))]
    exact w34 j inside
  have w35_at37 : Filled s36 "candidate_vmax_3_value" 96 (f32 zero32) := by
    intro j inside
    rw [t36.frame "candidate_vmax_3_value" j (Or.inl (by decide))]
    exact w35 j inside
  obtain ⟨s37,t37⟩ := stepCandidate37 rest b fit s36
  have ran37 : s37=(runCandidate37 rest 98304 s36).val :=
    resultOfRun t37 (by rw [←widthCandidate37_exact]; exact (runCandidate37 rest 98304 s36).property)
  have w37 : Filled s37 "candidate_vsub_6" 98304 (f32 zero32) := by
    rw [ran37]
    exact observe_candidate37 rest 98304 s36 (by decide) w34_at37 w35_at37
  obtain ⟨s38,t38⟩ := stepCandidate38 rest b fit s37
  have ran38 : s38=(runCandidate38 rest 98304 s37).val :=
    resultOfRun t38 (by rw [←widthCandidate38_exact]; exact (runCandidate38 rest 98304 s37).property)
  have w38 : Filled s38 "candidate_vexp_2" 98304 (f32 one32) := by
    rw [ran38]
    exact observe_candidate38 rest 98304 s37 (by decide) w37
  obtain ⟨s39,t39⟩ := stepCandidate39 rest b fit s38
  have ran39 : s39=(runCandidate39 rest 96 s38).val :=
    resultOfRun t39 (by rw [←widthCandidate39_exact]; exact (runCandidate39 rest 96 s38).property)
  have w39 : Filled s39 "candidate_vsum_5" 96 (f32 vocabSize) := by
    rw [ran39]
    exact observe_candidate39 rest 96 s38 (by decide) w38
  obtain ⟨s40,t40⟩ := stepCandidate40 rest b fit s39
  have ran40 : s40=(runCandidate40 rest 96 s39).val :=
    resultOfRun t40 (by rw [←widthCandidate40_exact]; exact (runCandidate40 rest 96 s39).property)
  have w40 : Filled s40 "candidate_vlog_2" 96 (f32 logVocab) := by
    rw [ran40]
    exact observe_candidate40 rest 96 s39 (by decide) w39
  have w34_at37_at41 : Filled s40 "candidate_vto_copy_3" 98304 (f32 zero32) := by
    intro j inside
    rw [t40.frame "candidate_vto_copy_3" j (Or.inl (by decide)), t39.frame "candidate_vto_copy_3" j (Or.inl (by decide)), t38.frame "candidate_vto_copy_3" j (Or.inl (by decide)), t37.frame "candidate_vto_copy_3" j (Or.inl (by decide))]
    exact w34_at37 j inside
  have label_at41 : Entire s40 "parameter1" (signed 0) := by
    intro j
    rw [t40.frame "parameter1" j (Or.inl (by decide)), t39.frame "parameter1" j (Or.inl (by decide)), t38.frame "parameter1" j (Or.inl (by decide)), t37.frame "parameter1" j (Or.inl (by decide)), t36.frame "parameter1" j (Or.inl (by decide)), t35.frame "parameter1" j (Or.inl (by decide)), t34.frame "parameter1" j (Or.inl (by decide)), f33 "parameter1" j (by decide)]
    exact label j
  obtain ⟨s41,t41⟩ := stepCandidate41 rest b fit s40
  have ran41 : s41=(runCandidate41 rest 96 s40).val :=
    resultOfRun t41 (by rw [←widthCandidate41_exact]; exact (runCandidate41 rest 96 s40).property)
  have w41 : Filled s41 "candidate_vgather_2" 96 (f32 zero32) := by
    rw [ran41]
    exact observe_candidate41 rest 96 s40 (by decide) w34_at37_at41 label_at41
  have w35_at37_at42 : Filled s41 "candidate_vmax_3_value" 96 (f32 zero32) := by
    intro j inside
    rw [t41.frame "candidate_vmax_3_value" j (Or.inl (by decide)), t40.frame "candidate_vmax_3_value" j (Or.inl (by decide)), t39.frame "candidate_vmax_3_value" j (Or.inl (by decide)), t38.frame "candidate_vmax_3_value" j (Or.inl (by decide)), t37.frame "candidate_vmax_3_value" j (Or.inl (by decide))]
    exact w35_at37 j inside
  obtain ⟨s42,t42⟩ := stepCandidate42 rest b fit s41
  have ran42 : s42=(runCandidate42 rest 96 s41).val :=
    resultOfRun t42 (by rw [←widthCandidate42_exact]; exact (runCandidate42 rest 96 s41).property)
  have w42 : Filled s42 "candidate_vsub_7" 96 (f32 zero32) := by
    rw [ran42]
    exact observe_candidate42 rest 96 s41 (by decide) w41 w35_at37_at42
  have w40_at43 : Filled s42 "candidate_vlog_2" 96 (f32 logVocab) := by
    intro j inside
    rw [t42.frame "candidate_vlog_2" j (Or.inl (by decide)), t41.frame "candidate_vlog_2" j (Or.inl (by decide))]
    exact w40 j inside
  obtain ⟨s43,t43⟩ := stepCandidate43 rest b fit s42
  have ran43 : s43=(runCandidate43 rest 96 s42).val :=
    resultOfRun t43 (by rw [←widthCandidate43_exact]; exact (runCandidate43 rest 96 s42).property)
  have w43 : Filled s43 "candidate_vsub_8" 96 (f32 negativeLog) := by
    rw [ran43]
    exact observe_candidate43 rest 96 s42 (by decide) w42 w40_at43
  obtain ⟨s44,t44⟩ := stepCandidate44 rest b fit s43
  have ran44 : s44=(runCandidate44 rest 96 s43).val :=
    resultOfRun t44 (by rw [←widthCandidate44_exact]; exact (runCandidate44 rest 96 s43).property)
  have w44 : Filled s44 "candidate_vneg_2" 96 (f32 logVocab) := by
    rw [ran44]
    exact observe_candidate44 rest 96 s43 (by decide) w43
  have selected_at45 : Filled s44 "candidate_vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t44.frame "candidate_vto_copy" j (Or.inl (by decide)), t43.frame "candidate_vto_copy" j (Or.inl (by decide)), t42.frame "candidate_vto_copy" j (Or.inl (by decide)), t41.frame "candidate_vto_copy" j (Or.inl (by decide)), t40.frame "candidate_vto_copy" j (Or.inl (by decide)), t39.frame "candidate_vto_copy" j (Or.inl (by decide)), t38.frame "candidate_vto_copy" j (Or.inl (by decide)), t37.frame "candidate_vto_copy" j (Or.inl (by decide)), t36.frame "candidate_vto_copy" j (Or.inl (by decide)), t35.frame "candidate_vto_copy" j (Or.inl (by decide)), t34.frame "candidate_vto_copy" j (Or.inl (by decide)), f33 "candidate_vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s45,t45⟩ := stepCandidate45 rest b fit s44
  have ran45 : s45=(runCandidate45 rest 96 s44).val :=
    resultOfRun t45 (by rw [←widthCandidate45_exact]; exact (runCandidate45 rest 96 s44).property)
  have w45 : Filled s45 "candidate_vmul_3" 96 (f32 logVocab) := by
    rw [ran45]
    exact observe_candidate45 rest 96 s44 (by decide) w44 selected_at45
  obtain ⟨s46,t46⟩ := stepCandidate46 rest b fit s45
  have ran46 : s46=(runCandidate46 rest 1 s45).val :=
    resultOfRun t46 (by rw [←widthCandidate46_exact]; exact (runCandidate46 rest 1 s45).property)
  have w46 : s46.mem "candidate_vsum_6" 0=f32 (chunk96) := by
    rw [ran46]
    exact observe_candidate46 rest s45 w45
  have previous_at47 : s46.mem "candidate_vadd_1" 0=f32 (acc) := by
    rw [t46.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t45.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t44.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t43.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t42.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t41.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t40.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t39.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t38.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t37.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t36.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t35.frame "candidate_vadd_1" 0 (Or.inl (by decide)), t34.frame "candidate_vadd_1" 0 (Or.inl (by decide)), f33 "candidate_vadd_1" 0 (by decide)]
    exact previous
  obtain ⟨s47,t47⟩ := stepCandidate47 rest b fit s46
  have ran47 : s47=(runCandidate47 rest 1 s46).val :=
    resultOfRun t47 (by rw [←widthCandidate47_exact]; exact (runCandidate47 rest 1 s46).property)
  have w47 : s47.mem "candidate_vadd_2" 0=f32 (FP.add .ieeeValue acc chunk96) := by
    rw [ran47]
    exact observe_candidate47 rest s46 acc chunk96 previous_at47 w46
  refine ⟨s47,t33.concat (t34.trace.concat (t35.trace.concat (t36.trace.concat (t37.trace.concat (t38.trace.concat (t39.trace.concat (t40.trace.concat (t41.trace.concat (t42.trace.concat (t43.trace.concat (t44.trace.concat (t45.trace.concat (t46.trace.concat (t47.trace)))))))))))))),w47,?_⟩
  · intro r i outside
    have avoid33 : r ≠ "candidate_vmm_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid34 : r ≠ "candidate_vto_copy_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid35 : r ≠ "candidate_vmax_3_value" := by intro equal; apply outside; rw [equal]; simp
    have avoid36 : r ≠ "candidate_vmax_3_index" := by intro equal; apply outside; rw [equal]; simp
    have avoid37 : r ≠ "candidate_vsub_6" := by intro equal; apply outside; rw [equal]; simp
    have avoid38 : r ≠ "candidate_vexp_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid39 : r ≠ "candidate_vsum_5" := by intro equal; apply outside; rw [equal]; simp
    have avoid40 : r ≠ "candidate_vlog_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid41 : r ≠ "candidate_vgather_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid42 : r ≠ "candidate_vsub_7" := by intro equal; apply outside; rw [equal]; simp
    have avoid43 : r ≠ "candidate_vsub_8" := by intro equal; apply outside; rw [equal]; simp
    have avoid44 : r ≠ "candidate_vneg_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid45 : r ≠ "candidate_vmul_3" := by intro equal; apply outside; rw [equal]; simp
    have avoid46 : r ≠ "candidate_vsum_6" := by intro equal; apply outside; rw [equal]; simp
    have avoid47 : r ≠ "candidate_vadd_2" := by intro equal; apply outside; rw [equal]; simp
    rw [t47.frame r i (Or.inl avoid47),
      t46.frame r i (Or.inl avoid46),
      t45.frame r i (Or.inl avoid45),
      t44.frame r i (Or.inl avoid44),
      t43.frame r i (Or.inl avoid43),
      t42.frame r i (Or.inl avoid42),
      t41.frame r i (Or.inl avoid41),
      t40.frame r i (Or.inl avoid40),
      t39.frame r i (Or.inl avoid39),
      t38.frame r i (Or.inl avoid38),
      t37.frame r i (Or.inl avoid37),
      t36.frame r i (Or.inl avoid36),
      t35.frame r i (Or.inl avoid35),
      t34.frame r i (Or.inl avoid34),
      f33 r i avoid33]

#axiomsClean candidate_chunk2

end
end VeriTile.Triton.FP.ChunkedLM
