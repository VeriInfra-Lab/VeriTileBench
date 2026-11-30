import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.MatrixSchedule
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original3MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original4Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original4Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original5Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original5Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original6Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original7Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original7Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original8Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original8Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original9Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original9Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original10Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original10Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original11Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original11Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original12Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original12Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original13Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original13Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original14Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original14Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original15Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original15Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original16Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_fwd.Proofs.FP.Original16ScalarWords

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

theorem original_chunk0 (rest : Algebra Word) (b : RegionName→Nat) (fit : Fits b)
    (s : State Word)
    (input : Entire s "input0" (bf plus16)) (scaled : Entire s "vmul" (bf plus16)) (label : Entire s "parameter1" (signed 0)) (selected : Filled s "vto_copy" 320 (f32 one32)) :
    ∃ t, Trace (model rest) b (original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++ original8.surfaceBody ++ original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++ original12.surfaceBody ++ original13.surfaceBody ++ original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody) s t ∧
      (t.mem "vsum_2" 0=f32 (originalWord)) ∧
      (∀ (r : RegionName) i, r ∉ (["vmm", "vto_copy_1", "vmax_1_value", "vmax_1_index", "vsub", "vexp", "vsum_1", "vlog", "vgather", "vsub_1", "vsub_2", "vneg", "vmul_1", "vsum_2"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s3,t3,f3,w3⟩ := execute_original3_matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "vmul" 65536 (by decide)) (fit "vmm" 327680 (by decide))
  obtain ⟨s4,t4⟩ := stepOriginal4 rest b fit s3
  have ran4 : s4=(runOriginal4 rest 327680 s3).val :=
    resultOfRun t4 (by rw [←widthOriginal4_exact]; exact (runOriginal4 rest 327680 s3).property)
  have w4 : Filled s4 "vto_copy_1" 327680 (f32 zero32) := by
    rw [ran4]
    exact observe_original4 rest 327680 s3 (by decide) w3
  obtain ⟨s5,t5⟩ := stepOriginal5 rest b fit s4
  have ran5 : s5=(runOriginal5 rest 320 s4).val :=
    resultOfRun t5 (by rw [←widthOriginal5_exact]; exact (runOriginal5 rest 320 s4).property)
  have w5 : Filled s5 "vmax_1_value" 320 (f32 zero32) := by
    rw [ran5]
    exact observe_original5 rest 320 s4 (by decide) w4
  obtain ⟨s6,t6⟩ := stepOriginal6 rest b fit s5
  have w4_at7 : Filled s6 "vto_copy_1" 327680 (f32 zero32) := by
    intro j inside
    rw [t6.frame "vto_copy_1" j (Or.inl (by decide)), t5.frame "vto_copy_1" j (Or.inl (by decide))]
    exact w4 j inside
  have w5_at7 : Filled s6 "vmax_1_value" 320 (f32 zero32) := by
    intro j inside
    rw [t6.frame "vmax_1_value" j (Or.inl (by decide))]
    exact w5 j inside
  obtain ⟨s7,t7⟩ := stepOriginal7 rest b fit s6
  have ran7 : s7=(runOriginal7 rest 327680 s6).val :=
    resultOfRun t7 (by rw [←widthOriginal7_exact]; exact (runOriginal7 rest 327680 s6).property)
  have w7 : Filled s7 "vsub" 327680 (f32 zero32) := by
    rw [ran7]
    exact observe_original7 rest 327680 s6 (by decide) w4_at7 w5_at7
  obtain ⟨s8,t8⟩ := stepOriginal8 rest b fit s7
  have ran8 : s8=(runOriginal8 rest 327680 s7).val :=
    resultOfRun t8 (by rw [←widthOriginal8_exact]; exact (runOriginal8 rest 327680 s7).property)
  have w8 : Filled s8 "vexp" 327680 (f32 one32) := by
    rw [ran8]
    exact observe_original8 rest 327680 s7 (by decide) w7
  obtain ⟨s9,t9⟩ := stepOriginal9 rest b fit s8
  have ran9 : s9=(runOriginal9 rest 320 s8).val :=
    resultOfRun t9 (by rw [←widthOriginal9_exact]; exact (runOriginal9 rest 320 s8).property)
  have w9 : Filled s9 "vsum_1" 320 (f32 vocabSize) := by
    rw [ran9]
    exact observe_original9 rest 320 s8 (by decide) w8
  obtain ⟨s10,t10⟩ := stepOriginal10 rest b fit s9
  have ran10 : s10=(runOriginal10 rest 320 s9).val :=
    resultOfRun t10 (by rw [←widthOriginal10_exact]; exact (runOriginal10 rest 320 s9).property)
  have w10 : Filled s10 "vlog" 320 (f32 logVocab) := by
    rw [ran10]
    exact observe_original10 rest 320 s9 (by decide) w9
  have w4_at7_at11 : Filled s10 "vto_copy_1" 327680 (f32 zero32) := by
    intro j inside
    rw [t10.frame "vto_copy_1" j (Or.inl (by decide)), t9.frame "vto_copy_1" j (Or.inl (by decide)), t8.frame "vto_copy_1" j (Or.inl (by decide)), t7.frame "vto_copy_1" j (Or.inl (by decide))]
    exact w4_at7 j inside
  have label_at11 : Entire s10 "parameter1" (signed 0) := by
    intro j
    rw [t10.frame "parameter1" j (Or.inl (by decide)), t9.frame "parameter1" j (Or.inl (by decide)), t8.frame "parameter1" j (Or.inl (by decide)), t7.frame "parameter1" j (Or.inl (by decide)), t6.frame "parameter1" j (Or.inl (by decide)), t5.frame "parameter1" j (Or.inl (by decide)), t4.frame "parameter1" j (Or.inl (by decide)), f3 "parameter1" j (by decide)]
    exact label j
  obtain ⟨s11,t11⟩ := stepOriginal11 rest b fit s10
  have ran11 : s11=(runOriginal11 rest 320 s10).val :=
    resultOfRun t11 (by rw [←widthOriginal11_exact]; exact (runOriginal11 rest 320 s10).property)
  have w11 : Filled s11 "vgather" 320 (f32 zero32) := by
    rw [ran11]
    exact observe_original11 rest 320 s10 (by decide) w4_at7_at11 label_at11
  have w5_at7_at12 : Filled s11 "vmax_1_value" 320 (f32 zero32) := by
    intro j inside
    rw [t11.frame "vmax_1_value" j (Or.inl (by decide)), t10.frame "vmax_1_value" j (Or.inl (by decide)), t9.frame "vmax_1_value" j (Or.inl (by decide)), t8.frame "vmax_1_value" j (Or.inl (by decide)), t7.frame "vmax_1_value" j (Or.inl (by decide))]
    exact w5_at7 j inside
  obtain ⟨s12,t12⟩ := stepOriginal12 rest b fit s11
  have ran12 : s12=(runOriginal12 rest 320 s11).val :=
    resultOfRun t12 (by rw [←widthOriginal12_exact]; exact (runOriginal12 rest 320 s11).property)
  have w12 : Filled s12 "vsub_1" 320 (f32 zero32) := by
    rw [ran12]
    exact observe_original12 rest 320 s11 (by decide) w11 w5_at7_at12
  have w10_at13 : Filled s12 "vlog" 320 (f32 logVocab) := by
    intro j inside
    rw [t12.frame "vlog" j (Or.inl (by decide)), t11.frame "vlog" j (Or.inl (by decide))]
    exact w10 j inside
  obtain ⟨s13,t13⟩ := stepOriginal13 rest b fit s12
  have ran13 : s13=(runOriginal13 rest 320 s12).val :=
    resultOfRun t13 (by rw [←widthOriginal13_exact]; exact (runOriginal13 rest 320 s12).property)
  have w13 : Filled s13 "vsub_2" 320 (f32 negativeLog) := by
    rw [ran13]
    exact observe_original13 rest 320 s12 (by decide) w12 w10_at13
  obtain ⟨s14,t14⟩ := stepOriginal14 rest b fit s13
  have ran14 : s14=(runOriginal14 rest 320 s13).val :=
    resultOfRun t14 (by rw [←widthOriginal14_exact]; exact (runOriginal14 rest 320 s13).property)
  have w14 : Filled s14 "vneg" 320 (f32 logVocab) := by
    rw [ran14]
    exact observe_original14 rest 320 s13 (by decide) w13
  have selected_at15 : Filled s14 "vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t14.frame "vto_copy" j (Or.inl (by decide)), t13.frame "vto_copy" j (Or.inl (by decide)), t12.frame "vto_copy" j (Or.inl (by decide)), t11.frame "vto_copy" j (Or.inl (by decide)), t10.frame "vto_copy" j (Or.inl (by decide)), t9.frame "vto_copy" j (Or.inl (by decide)), t8.frame "vto_copy" j (Or.inl (by decide)), t7.frame "vto_copy" j (Or.inl (by decide)), t6.frame "vto_copy" j (Or.inl (by decide)), t5.frame "vto_copy" j (Or.inl (by decide)), t4.frame "vto_copy" j (Or.inl (by decide)), f3 "vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s15,t15⟩ := stepOriginal15 rest b fit s14
  have ran15 : s15=(runOriginal15 rest 320 s14).val :=
    resultOfRun t15 (by rw [←widthOriginal15_exact]; exact (runOriginal15 rest 320 s14).property)
  have w15 : Filled s15 "vmul_1" 320 (f32 logVocab) := by
    rw [ran15]
    exact observe_original15 rest 320 s14 (by decide) w14 selected_at15
  obtain ⟨s16,t16⟩ := stepOriginal16 rest b fit s15
  have ran16 : s16=(runOriginal16 rest 1 s15).val :=
    resultOfRun t16 (by rw [←widthOriginal16_exact]; exact (runOriginal16 rest 1 s15).property)
  have w16 : s16.mem "vsum_2" 0=f32 (originalWord) := by
    rw [ran16]
    exact observe_original16 rest s15 w15
  refine ⟨s16,t3.concat (t4.trace.concat (t5.trace.concat (t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat (t11.trace.concat (t12.trace.concat (t13.trace.concat (t14.trace.concat (t15.trace.concat (t16.trace))))))))))))),w16,?_⟩
  · intro r i outside
    have avoid3 : r ≠ "vmm" := by intro equal; apply outside; rw [equal]; simp
    have avoid4 : r ≠ "vto_copy_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid5 : r ≠ "vmax_1_value" := by intro equal; apply outside; rw [equal]; simp
    have avoid6 : r ≠ "vmax_1_index" := by intro equal; apply outside; rw [equal]; simp
    have avoid7 : r ≠ "vsub" := by intro equal; apply outside; rw [equal]; simp
    have avoid8 : r ≠ "vexp" := by intro equal; apply outside; rw [equal]; simp
    have avoid9 : r ≠ "vsum_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid10 : r ≠ "vlog" := by intro equal; apply outside; rw [equal]; simp
    have avoid11 : r ≠ "vgather" := by intro equal; apply outside; rw [equal]; simp
    have avoid12 : r ≠ "vsub_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid13 : r ≠ "vsub_2" := by intro equal; apply outside; rw [equal]; simp
    have avoid14 : r ≠ "vneg" := by intro equal; apply outside; rw [equal]; simp
    have avoid15 : r ≠ "vmul_1" := by intro equal; apply outside; rw [equal]; simp
    have avoid16 : r ≠ "vsum_2" := by intro equal; apply outside; rw [equal]; simp
    rw [t16.frame r i (Or.inl avoid16),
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

#axiomsClean original_chunk0

end
end VeriTile.Triton.FP.ChunkedLM
