import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.StageBounds
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Pointwise
import bench.pretrain_kernels.tasks.local_mla_rope_fused_demb.Proofs.FP.WriteStep
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original3MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original4Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original4Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original5Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original5Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original6Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original6Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original7Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original7Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original8Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original8Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original9Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original9Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original10Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original10Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original11Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original11Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original12Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original12Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original13Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original13Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original14Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original14Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original15Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original15Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original16Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original16Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original17Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original17Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original18Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original18Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original19Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original20Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original21Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original21Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original22Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original23Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original24Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original25Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original25Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original26Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original26Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original27Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original28Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original29Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original29Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original30Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original30Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original31Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original31Words
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original32MatrixWords
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original33Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_wgrad.Proofs.FP.Original33Words

namespace VeriTile.Triton.FP.ChunkedLM.WGrad
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.ChunkedLM (model bf f32 pred signed Filled Entire vocabSize)
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
open VeriTile.Triton.FP.FA4MLA.Prefill (MatrixFrame)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 32000000
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_chunk0 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b)
    (s : State Word)
    (input : ∀ i, s.mem "input0" i = bf (inputWord i))
    (labels : Entire s "parameter1" (signed 0))
    (scaled : Entire s "vmul" (bf plus16))
    (selected : Filled s "vto_copy" 320 (f32 one32))
    (upstream : Entire s "input1" (bf upstream16)) :
    ∃ t, Trace (model rest) b (original3.surfaceBody ++ original4.surfaceBody ++ original5.surfaceBody ++ original6.surfaceBody ++ original7.surfaceBody ++ original8.surfaceBody ++ original9.surfaceBody ++ original10.surfaceBody ++ original11.surfaceBody ++ original12.surfaceBody ++ original13.surfaceBody ++ original14.surfaceBody ++ original15.surfaceBody ++ original16.surfaceBody ++ original17.surfaceBody ++ original18.surfaceBody ++ original19.surfaceBody ++ original20.surfaceBody ++ original21.surfaceBody ++ original22.surfaceBody ++ original23.surfaceBody ++ original24.surfaceBody ++ original25.surfaceBody ++ original26.surfaceBody ++ original27.surfaceBody ++ original28.surfaceBody ++ original29.surfaceBody ++ original30.surfaceBody ++ original31.surfaceBody ++ original32.surfaceBody ++ original33.surfaceBody) s t ∧
      (t.mem "out" 64 = bf plus16) ∧
      (∀ (r : RegionName) i, r ∉ (["vmm", "vto_copy_1", "vmax_1_value", "vmax_1_index", "vsub", "vexp", "vsum_1", "vto_copy_2", "vmul_2", "vneg_1", "vneg_2", "vsub_3", "vexp_1", "vdiv", "vmul_3", "vneg_3", "vsum_4", "vadd", "vneg_4", "vscatter_add", "vgather_1", "vadd_1", "vadd_2", "vscatter", "vgather_2", "vadd_3", "vadd_4", "vscatter_1", "vto_copy_3", "vmm_1", "out"] : List RegionName) → t.mem r i=s.mem r i) := by
  obtain ⟨s3,t3,f3,v3⟩ := observeOriginal3Matrix rest b s input scaled (fit "input0" 20480 (by decide)) (fit "vmul" 65536 (by decide)) (fit "vmm" 327680 (by decide))
  have w3 : Filled s3 "vmm" 327680 (bf plus16) := v3
  obtain ⟨s4,t4⟩ := stepOriginal4 rest b fit s3
  have ran4 : s4 = (runOriginal4 rest 327680 s3).val :=
    resultOfRun t4 (by rw [←widthOriginal4_exact]; exact (runOriginal4 rest 327680 s3).property)
  have w4 : Filled s4 "vto_copy_1" 327680 (f32 zero32) := by
    rw [ran4]
    exact observeOriginal4 rest 327680 s3 (by decide) w3
  obtain ⟨s5,t5⟩ := stepOriginal5 rest b fit s4
  have ran5 : s5 = (runOriginal5 rest 320 s4).val :=
    resultOfRun t5 (by rw [←widthOriginal5_exact]; exact (runOriginal5 rest 320 s4).property)
  have w5 : Filled s5 "vmax_1_value" 320 (f32 zero32) := by
    rw [ran5]
    exact observeOriginal5 rest 320 s4 (by decide) w4
  have w4_at6 : Filled s5 "vto_copy_1" 327680 (f32 zero32) := by
    intro j inside
    rw [t5.frame "vto_copy_1" j (Or.inl (by decide))]
    exact w4 j inside
  obtain ⟨s6,t6⟩ := stepOriginal6 rest b fit s5
  have ran6 : s6 = (runOriginal6 rest 320 s5).val :=
    resultOfRun t6 (by rw [←widthOriginal6_exact]; exact (runOriginal6 rest 320 s5).property)
  have w6 : Filled s6 "vmax_1_index" 320 (signed 0) := by
    rw [ran6]
    exact observeOriginal6 rest 320 s5 (by decide) w4_at6
  have w4_at6_at7 : Filled s6 "vto_copy_1" 327680 (f32 zero32) := by
    intro j inside
    rw [t6.frame "vto_copy_1" j (Or.inl (by decide))]
    exact w4_at6 j inside
  have w5_at7 : Filled s6 "vmax_1_value" 320 (f32 zero32) := by
    intro j inside
    rw [t6.frame "vmax_1_value" j (Or.inl (by decide))]
    exact w5 j inside
  obtain ⟨s7,t7⟩ := stepOriginal7 rest b fit s6
  have ran7 : s7 = (runOriginal7 rest 327680 s6).val :=
    resultOfRun t7 (by rw [←widthOriginal7_exact]; exact (runOriginal7 rest 327680 s6).property)
  have w7 : Filled s7 "vsub" 327680 (f32 zero32) := by
    rw [ran7]
    exact observeOriginal7 rest 327680 s6 (by decide) w4_at6_at7 w5_at7
  obtain ⟨s8,t8⟩ := stepOriginal8 rest b fit s7
  have ran8 : s8 = (runOriginal8 rest 327680 s7).val :=
    resultOfRun t8 (by rw [←widthOriginal8_exact]; exact (runOriginal8 rest 327680 s7).property)
  have w8 : Filled s8 "vexp" 327680 (f32 one32) := by
    rw [ran8]
    exact observeOriginal8 rest 327680 s7 (by decide) w7
  obtain ⟨s9,t9⟩ := stepOriginal9 rest b fit s8
  have ran9 : s9 = (runOriginal9 rest 320 s8).val :=
    resultOfRun t9 (by rw [←widthOriginal9_exact]; exact (runOriginal9 rest 320 s8).property)
  have w9 : Filled s9 "vsum_1" 320 (f32 vocabSize) := by
    rw [ran9]
    exact observeOriginal9 rest 320 s8 (by decide) w8
  have upstream_at10 : Entire s9 "input1" (bf upstream16) := by
    intro j
    rw [t9.frame "input1" j (Or.inl (by decide)), t8.frame "input1" j (Or.inl (by decide)), t7.frame "input1" j (Or.inl (by decide)), t6.frame "input1" j (Or.inl (by decide)), t5.frame "input1" j (Or.inl (by decide)), t4.frame "input1" j (Or.inl (by decide)), f3 "input1" j (by decide)]
    exact upstream j
  obtain ⟨s10,t10⟩ := stepOriginal10 rest b fit s9
  have ran10 : s10 = (runOriginal10 rest 1 s9).val :=
    resultOfRun t10 (by rw [←widthOriginal10_exact]; exact (runOriginal10 rest 1 s9).property)
  have w10 : s10.mem "vto_copy_2" 0 = f32 vocabSize := by
    rw [ran10]
    exact observeOriginal10 rest 1 s9 (by decide) upstream_at10
  have selected_at11 : Filled s10 "vto_copy" 320 (f32 one32) := by
    intro j inside
    rw [t10.frame "vto_copy" j (Or.inl (by decide)), t9.frame "vto_copy" j (Or.inl (by decide)), t8.frame "vto_copy" j (Or.inl (by decide)), t7.frame "vto_copy" j (Or.inl (by decide)), t6.frame "vto_copy" j (Or.inl (by decide)), t5.frame "vto_copy" j (Or.inl (by decide)), t4.frame "vto_copy" j (Or.inl (by decide)), f3 "vto_copy" j (by decide)]
    exact selected j inside
  obtain ⟨s11,t11⟩ := stepOriginal11 rest b fit s10
  have ran11 : s11 = (runOriginal11 rest 320 s10).val :=
    resultOfRun t11 (by rw [←widthOriginal11_exact]; exact (runOriginal11 rest 320 s10).property)
  have w11 : Filled s11 "vmul_2" 320 (f32 vocabSize) := by
    rw [ran11]
    exact observeOriginal11 rest 320 s10 (by decide) w10 selected_at11
  obtain ⟨s12,t12⟩ := stepOriginal12 rest b fit s11
  have ran12 : s12 = (runOriginal12 rest 320 s11).val :=
    resultOfRun t12 (by rw [←widthOriginal12_exact]; exact (runOriginal12 rest 320 s11).property)
  have w12 : Filled s12 "vneg_1" 320 (f32 vocabSize.neg) := by
    rw [ran12]
    exact observeOriginal12 rest 320 s11 (by decide) w11
  obtain ⟨s13,t13⟩ := stepOriginal13 rest b fit s12
  have ran13 : s13 = (runOriginal13 rest 320 s12).val :=
    resultOfRun t13 (by rw [←widthOriginal13_exact]; exact (runOriginal13 rest 320 s12).property)
  have w13 : Filled s13 "vneg_2" 320 (f32 vocabSize) := by
    rw [ran13]
    exact observeOriginal13 rest 320 s12 (by decide) w12
  have w4_at6_at7_at14 : Filled s13 "vto_copy_1" 327680 (f32 zero32) := by
    intro j inside
    rw [t13.frame "vto_copy_1" j (Or.inl (by decide)), t12.frame "vto_copy_1" j (Or.inl (by decide)), t11.frame "vto_copy_1" j (Or.inl (by decide)), t10.frame "vto_copy_1" j (Or.inl (by decide)), t9.frame "vto_copy_1" j (Or.inl (by decide)), t8.frame "vto_copy_1" j (Or.inl (by decide)), t7.frame "vto_copy_1" j (Or.inl (by decide))]
    exact w4_at6_at7 j inside
  have w5_at7_at14 : Filled s13 "vmax_1_value" 320 (f32 zero32) := by
    intro j inside
    rw [t13.frame "vmax_1_value" j (Or.inl (by decide)), t12.frame "vmax_1_value" j (Or.inl (by decide)), t11.frame "vmax_1_value" j (Or.inl (by decide)), t10.frame "vmax_1_value" j (Or.inl (by decide)), t9.frame "vmax_1_value" j (Or.inl (by decide)), t8.frame "vmax_1_value" j (Or.inl (by decide)), t7.frame "vmax_1_value" j (Or.inl (by decide))]
    exact w5_at7 j inside
  obtain ⟨s14,t14⟩ := stepOriginal14 rest b fit s13
  have ran14 : s14 = (runOriginal14 rest 327680 s13).val :=
    resultOfRun t14 (by rw [←widthOriginal14_exact]; exact (runOriginal14 rest 327680 s13).property)
  have w14 : Filled s14 "vsub_3" 327680 (f32 zero32) := by
    rw [ran14]
    exact observeOriginal14 rest 327680 s13 (by decide) w4_at6_at7_at14 w5_at7_at14
  obtain ⟨s15,t15⟩ := stepOriginal15 rest b fit s14
  have ran15 : s15 = (runOriginal15 rest 327680 s14).val :=
    resultOfRun t15 (by rw [←widthOriginal15_exact]; exact (runOriginal15 rest 327680 s14).property)
  have w15 : Filled s15 "vexp_1" 327680 (f32 one32) := by
    rw [ran15]
    exact observeOriginal15 rest 327680 s14 (by decide) w14
  have w13_at16 : Filled s15 "vneg_2" 320 (f32 vocabSize) := by
    intro j inside
    rw [t15.frame "vneg_2" j (Or.inl (by decide)), t14.frame "vneg_2" j (Or.inl (by decide))]
    exact w13 j inside
  have w9_at16 : Filled s15 "vsum_1" 320 (f32 vocabSize) := by
    intro j inside
    rw [t15.frame "vsum_1" j (Or.inl (by decide)), t14.frame "vsum_1" j (Or.inl (by decide)), t13.frame "vsum_1" j (Or.inl (by decide)), t12.frame "vsum_1" j (Or.inl (by decide)), t11.frame "vsum_1" j (Or.inl (by decide)), t10.frame "vsum_1" j (Or.inl (by decide))]
    exact w9 j inside
  obtain ⟨s16,t16⟩ := stepOriginal16 rest b fit s15
  have ran16 : s16 = (runOriginal16 rest 320 s15).val :=
    resultOfRun t16 (by rw [←widthOriginal16_exact]; exact (runOriginal16 rest 320 s15).property)
  have w16 : Filled s16 "vdiv" 320 (f32 one32) := by
    rw [ran16]
    exact observeOriginal16 rest 320 s15 (by decide) w13_at16 w9_at16
  have w15_at17 : Filled s16 "vexp_1" 327680 (f32 one32) := by
    intro j inside
    rw [t16.frame "vexp_1" j (Or.inl (by decide))]
    exact w15 j inside
  obtain ⟨s17,t17⟩ := stepOriginal17 rest b fit s16
  have ran17 : s17 = (runOriginal17 rest 327680 s16).val :=
    resultOfRun t17 (by rw [←widthOriginal17_exact]; exact (runOriginal17 rest 327680 s16).property)
  have w17 : Filled s17 "vmul_3" 327680 (f32 one32) := by
    rw [ran17]
    exact observeOriginal17 rest 327680 s16 (by decide) w16 w15_at17
  obtain ⟨s18,t18⟩ := stepOriginal18 rest b fit s17
  have ran18 : s18 = (runOriginal18 rest 327680 s17).val :=
    resultOfRun t18 (by rw [←widthOriginal18_exact]; exact (runOriginal18 rest 327680 s17).property)
  have w18 : Filled s18 "vneg_3" 327680 (f32 one32.neg) := by
    rw [ran18]
    exact observeOriginal18 rest 327680 s17 (by decide) w17
  obtain ⟨s19,t19⟩ := stepOriginal19 rest b fit s18
  obtain ⟨s20,t20⟩ := stepOriginal20 rest b fit s19
  have w18_at21 : Filled s20 "vneg_3" 327680 (f32 one32.neg) := by
    intro j inside
    rw [t20.frame "vneg_3" j (Or.inl (by decide)), t19.frame "vneg_3" j (Or.inl (by decide))]
    exact w18 j inside
  obtain ⟨s21,t21⟩ := stepOriginal21 rest b fit s20
  have ran21 : s21 = (runOriginal21 rest 327680 s20).val :=
    resultOfRun t21 (by rw [←widthOriginal21_exact]; exact (runOriginal21 rest 327680 s20).property)
  have w21 : Filled s21 "vneg_4" 327680 (f32 one32) := by
    rw [ran21]
    exact observeOriginal21 rest 327680 s20 (by decide) w18_at21
  obtain ⟨s22,t22⟩ := stepOriginal22 rest b fit s21
  obtain ⟨s23,t23⟩ := stepOriginal23 rest b fit s22
  obtain ⟨s24,t24⟩ := stepOriginal24 rest b fit s23
  have w21_at25 : Filled s24 "vneg_4" 327680 (f32 one32) := by
    intro j inside
    rw [t24.frame "vneg_4" j (Or.inl (by decide)), t23.frame "vneg_4" j (Or.inl (by decide)), t22.frame "vneg_4" j (Or.inl (by decide))]
    exact w21 j inside
  obtain ⟨s25,t25⟩ := stepOriginal25 rest b fit s24
  have ran25 : s25 = (runOriginal25 rest 327680 s24).val :=
    resultOfRun t25 (by rw [←widthOriginal25_exact]; exact (runOriginal25 rest 327680 s24).property)
  have w25 : AtClassOne s25 "vadd_2" 320 (f32 one32) := by
    rw [ran25]
    exact observeOriginal25 rest 327680 s24 (by decide) w21_at25
  have labels_at26 : Entire s25 "parameter1" (signed 0) := by
    intro j
    rw [t25.frame "parameter1" j (Or.inl (by decide)), t24.frame "parameter1" j (Or.inl (by decide)), t23.frame "parameter1" j (Or.inl (by decide)), t22.frame "parameter1" j (Or.inl (by decide)), t21.frame "parameter1" j (Or.inl (by decide)), t20.frame "parameter1" j (Or.inl (by decide)), t19.frame "parameter1" j (Or.inl (by decide)), t18.frame "parameter1" j (Or.inl (by decide)), t17.frame "parameter1" j (Or.inl (by decide)), t16.frame "parameter1" j (Or.inl (by decide)), t15.frame "parameter1" j (Or.inl (by decide)), t14.frame "parameter1" j (Or.inl (by decide)), t13.frame "parameter1" j (Or.inl (by decide)), t12.frame "parameter1" j (Or.inl (by decide)), t11.frame "parameter1" j (Or.inl (by decide)), t10.frame "parameter1" j (Or.inl (by decide)), t9.frame "parameter1" j (Or.inl (by decide)), t8.frame "parameter1" j (Or.inl (by decide)), t7.frame "parameter1" j (Or.inl (by decide)), t6.frame "parameter1" j (Or.inl (by decide)), t5.frame "parameter1" j (Or.inl (by decide)), t4.frame "parameter1" j (Or.inl (by decide)), f3 "parameter1" j (by decide)]
    exact labels j
  obtain ⟨s26,t26⟩ := stepOriginal26 rest b fit s25
  have ran26 : s26 = (runOriginal26 rest 327680 s25).val :=
    resultOfRun t26 (by rw [←widthOriginal26_exact]; exact (runOriginal26 rest 327680 s25).property)
  have w26 : AtClassOne s26 "vscatter" 320 (f32 one32) := by
    rw [ran26]
    exact observeOriginal26 rest 327680 s25 (by decide) w25 labels_at26
  obtain ⟨s27,t27⟩ := stepOriginal27 rest b fit s26
  obtain ⟨s28,t28⟩ := stepOriginal28 rest b fit s27
  have w26_at29 : AtClassOne s28 "vscatter" 320 (f32 one32) := by
    intro j inside
    rw [t28.frame "vscatter" (j*1024+1) (Or.inl (by decide)), t27.frame "vscatter" (j*1024+1) (Or.inl (by decide))]
    exact w26 j inside
  obtain ⟨s29,t29⟩ := stepOriginal29 rest b fit s28
  have ran29 : s29 = (runOriginal29 rest 327680 s28).val :=
    resultOfRun t29 (by rw [←widthOriginal29_exact]; exact (runOriginal29 rest 327680 s28).property)
  have w29 : AtClassOne s29 "vadd_4" 320 (f32 one32) := by
    rw [ran29]
    exact observeOriginal29 rest 327680 s28 (by decide) w26_at29
  have w6_at30 : Filled s29 "vmax_1_index" 320 (signed 0) := by
    intro j inside
    rw [t29.frame "vmax_1_index" j (Or.inl (by decide)), t28.frame "vmax_1_index" j (Or.inl (by decide)), t27.frame "vmax_1_index" j (Or.inl (by decide)), t26.frame "vmax_1_index" j (Or.inl (by decide)), t25.frame "vmax_1_index" j (Or.inl (by decide)), t24.frame "vmax_1_index" j (Or.inl (by decide)), t23.frame "vmax_1_index" j (Or.inl (by decide)), t22.frame "vmax_1_index" j (Or.inl (by decide)), t21.frame "vmax_1_index" j (Or.inl (by decide)), t20.frame "vmax_1_index" j (Or.inl (by decide)), t19.frame "vmax_1_index" j (Or.inl (by decide)), t18.frame "vmax_1_index" j (Or.inl (by decide)), t17.frame "vmax_1_index" j (Or.inl (by decide)), t16.frame "vmax_1_index" j (Or.inl (by decide)), t15.frame "vmax_1_index" j (Or.inl (by decide)), t14.frame "vmax_1_index" j (Or.inl (by decide)), t13.frame "vmax_1_index" j (Or.inl (by decide)), t12.frame "vmax_1_index" j (Or.inl (by decide)), t11.frame "vmax_1_index" j (Or.inl (by decide)), t10.frame "vmax_1_index" j (Or.inl (by decide)), t9.frame "vmax_1_index" j (Or.inl (by decide)), t8.frame "vmax_1_index" j (Or.inl (by decide)), t7.frame "vmax_1_index" j (Or.inl (by decide))]
    exact w6 j inside
  obtain ⟨s30,t30⟩ := stepOriginal30 rest b fit s29
  have ran30 : s30 = (runOriginal30 rest 327680 s29).val :=
    resultOfRun t30 (by rw [←widthOriginal30_exact]; exact (runOriginal30 rest 327680 s29).property)
  have w30 : AtClassOne s30 "vscatter_1" 320 (f32 one32) := by
    rw [ran30]
    exact observeOriginal30 rest 327680 s29 (by decide) w29 w6_at30
  obtain ⟨s31,t31⟩ := stepOriginal31 rest b fit s30
  have ran31 : s31 = (runOriginal31 rest 327680 s30).val :=
    resultOfRun t31 (by rw [←widthOriginal31_exact]; exact (runOriginal31 rest 327680 s30).property)
  have w31 : AtClassOne s31 "vto_copy_3" 320 (bf unit16) := by
    rw [ran31]
    exact observeOriginal31 rest 327680 s30 (by decide) w30
  have input_at32 : ∀ i, s31.mem "input0" i = bf (inputWord i) := by
    intro j
    rw [t31.frame "input0" j (Or.inl (by decide)), t30.frame "input0" j (Or.inl (by decide)), t29.frame "input0" j (Or.inl (by decide)), t28.frame "input0" j (Or.inl (by decide)), t27.frame "input0" j (Or.inl (by decide)), t26.frame "input0" j (Or.inl (by decide)), t25.frame "input0" j (Or.inl (by decide)), t24.frame "input0" j (Or.inl (by decide)), t23.frame "input0" j (Or.inl (by decide)), t22.frame "input0" j (Or.inl (by decide)), t21.frame "input0" j (Or.inl (by decide)), t20.frame "input0" j (Or.inl (by decide)), t19.frame "input0" j (Or.inl (by decide)), t18.frame "input0" j (Or.inl (by decide)), t17.frame "input0" j (Or.inl (by decide)), t16.frame "input0" j (Or.inl (by decide)), t15.frame "input0" j (Or.inl (by decide)), t14.frame "input0" j (Or.inl (by decide)), t13.frame "input0" j (Or.inl (by decide)), t12.frame "input0" j (Or.inl (by decide)), t11.frame "input0" j (Or.inl (by decide)), t10.frame "input0" j (Or.inl (by decide)), t9.frame "input0" j (Or.inl (by decide)), t8.frame "input0" j (Or.inl (by decide)), t7.frame "input0" j (Or.inl (by decide)), t6.frame "input0" j (Or.inl (by decide)), t5.frame "input0" j (Or.inl (by decide)), t4.frame "input0" j (Or.inl (by decide)), f3 "input0" j (by decide)]
    exact input j
  have input_at32_feature_32 : ∀ i, i < 320 → s31.mem "input0" (i*64) = bf (inputWord (i*64)) := fun i _ => input_at32 (i*64)
  obtain ⟨s32,t32,f32,v32⟩ := observeOriginal32Matrix rest b s31 w31 input_at32_feature_32 (fit "vto_copy_3" 327680 (by decide)) (fit "input0" 20480 (by decide)) (fit "vmm_1" 65536 (by decide))
  have w32 : s32.mem "vmm_1" 64 = bf plus16 := by
    rw [original_dot_output] at v32
    rw [nonlabel_gradient.2.2.2.2.2.2] at v32
    exact v32
  obtain ⟨s33,t33⟩ := stepOriginal33 rest b fit s32
  have ran33 : s33 = (runOriginal33 rest 65536 s32).val :=
    resultOfRun t33 (by rw [←widthOriginal33_exact]; exact (runOriginal33 rest 65536 s32).property)
  have w33 : s33.mem "out" 64 = bf plus16 := by
    rw [ran33]
    exact observeOriginal33 rest 65536 s32 (by decide) (by decide) w32
  refine ⟨s33,t3.concat (t4.trace.concat (t5.trace.concat (t6.trace.concat (t7.trace.concat (t8.trace.concat (t9.trace.concat (t10.trace.concat (t11.trace.concat (t12.trace.concat (t13.trace.concat (t14.trace.concat (t15.trace.concat (t16.trace.concat (t17.trace.concat (t18.trace.concat (t19.trace.concat (t20.trace.concat (t21.trace.concat (t22.trace.concat (t23.trace.concat (t24.trace.concat (t25.trace.concat (t26.trace.concat (t27.trace.concat (t28.trace.concat (t29.trace.concat (t30.trace.concat (t31.trace.concat (t32.concat (t33.trace)))))))))))))))))))))))))))))),w33,?_⟩
  intro r i outside
  have avoid3 : r ≠ "vmm" := by intro same; apply outside; rw [same]; simp
  have avoid4 : r ≠ "vto_copy_1" := by intro same; apply outside; rw [same]; simp
  have avoid5 : r ≠ "vmax_1_value" := by intro same; apply outside; rw [same]; simp
  have avoid6 : r ≠ "vmax_1_index" := by intro same; apply outside; rw [same]; simp
  have avoid7 : r ≠ "vsub" := by intro same; apply outside; rw [same]; simp
  have avoid8 : r ≠ "vexp" := by intro same; apply outside; rw [same]; simp
  have avoid9 : r ≠ "vsum_1" := by intro same; apply outside; rw [same]; simp
  have avoid10 : r ≠ "vto_copy_2" := by intro same; apply outside; rw [same]; simp
  have avoid11 : r ≠ "vmul_2" := by intro same; apply outside; rw [same]; simp
  have avoid12 : r ≠ "vneg_1" := by intro same; apply outside; rw [same]; simp
  have avoid13 : r ≠ "vneg_2" := by intro same; apply outside; rw [same]; simp
  have avoid14 : r ≠ "vsub_3" := by intro same; apply outside; rw [same]; simp
  have avoid15 : r ≠ "vexp_1" := by intro same; apply outside; rw [same]; simp
  have avoid16 : r ≠ "vdiv" := by intro same; apply outside; rw [same]; simp
  have avoid17 : r ≠ "vmul_3" := by intro same; apply outside; rw [same]; simp
  have avoid18 : r ≠ "vneg_3" := by intro same; apply outside; rw [same]; simp
  have avoid19 : r ≠ "vsum_4" := by intro same; apply outside; rw [same]; simp
  have avoid20 : r ≠ "vadd" := by intro same; apply outside; rw [same]; simp
  have avoid21 : r ≠ "vneg_4" := by intro same; apply outside; rw [same]; simp
  have avoid22 : r ≠ "vscatter_add" := by intro same; apply outside; rw [same]; simp
  have avoid23 : r ≠ "vgather_1" := by intro same; apply outside; rw [same]; simp
  have avoid24 : r ≠ "vadd_1" := by intro same; apply outside; rw [same]; simp
  have avoid25 : r ≠ "vadd_2" := by intro same; apply outside; rw [same]; simp
  have avoid26 : r ≠ "vscatter" := by intro same; apply outside; rw [same]; simp
  have avoid27 : r ≠ "vgather_2" := by intro same; apply outside; rw [same]; simp
  have avoid28 : r ≠ "vadd_3" := by intro same; apply outside; rw [same]; simp
  have avoid29 : r ≠ "vadd_4" := by intro same; apply outside; rw [same]; simp
  have avoid30 : r ≠ "vscatter_1" := by intro same; apply outside; rw [same]; simp
  have avoid31 : r ≠ "vto_copy_3" := by intro same; apply outside; rw [same]; simp
  have avoid32 : r ≠ "vmm_1" := by intro same; apply outside; rw [same]; simp
  have avoid33 : r ≠ "out" := by intro same; apply outside; rw [same]; simp
  rw [t33.frame r i (Or.inl avoid33),
    f32 r i avoid32,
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
    t18.frame r i (Or.inl avoid18),
    t17.frame r i (Or.inl avoid17),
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

#axiomsClean original_chunk0

end
end VeriTile.Triton.FP.ChunkedLM.WGrad
