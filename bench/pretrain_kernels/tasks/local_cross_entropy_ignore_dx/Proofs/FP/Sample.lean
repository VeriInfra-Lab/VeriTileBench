import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.OriginalReadback
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.CandidateReadback
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Gather

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem transport_cell (a b : State Carrier) (region : RegionName) (off : Nat)
    (cell : Cell Carrier) (same : a=b) (word : a.mem region off=cell) : b.mem region off=cell := by
  subst b
  exact word

structure SampleInputs (s : State Carrier) : Prop where
  labels : ∀ j : Fin 256, s.mem "parameter0" j.val=labelCell
  predicate : ∀ j : Fin 256, s.mem "parameter1" j.val=oneCell
  logits : ∀ j : Fin 262144, s.mem "input0" j.val=posStorage
  upstream : ∀ j : Fin 256, s.mem "input1" j.val=negStorage

structure OriginalSample (rest : Algebra Carrier) (seed : State Carrier)
    (trace : OriginalTrace rest seed) : Prop where
  firstGather : ∀ j : Fin 256, trace.s21.mem "vwhere_1" j.val=labelCell
  secondGather : ∀ j : Fin 256, trace.s25.mem "vmax_1_index" j.val=labelCell
  output : ∀ j : Fin 262144, trace.s31.mem "out" j.val=posStorage

theorem original_sample (rest : Algebra Carrier) (seed : State Carrier)
    (trace : OriginalTrace rest seed) (input : SampleInputs seed) :
    OriginalSample rest seed trace := by
  have output_0 (j : Fin 256) :
      trace.s0.mem "vge" j.val=(activeCell) := by
    let computed := originalStage0Exec rest 256 seed
    have identified : (originalStage0Exec rest 256 seed).val=trace.s0 := Option.some.inj (computed.property.symm.trans trace.h0)
    have word : (originalStage0Exec rest 256 seed).val.mem "vge" j.val =
        (activeCell) := verify_original_0 rest 256 (by decide) seed (input.predicate) j
    exact transport_cell (originalStage0Exec rest 256 seed).val trace.s0
      "vge" j.val (activeCell) identified word
  have dependency_1_1 (j : Fin 256) :
      trace.s0.mem "parameter0" j.val=(labelCell) := by
    rw [original_frame_0 rest seed trace "parameter0" j.val (Or.inl (by decide))]
    exact input.labels j
  have output_1 (j : Fin 256) :
      trace.s1.mem "vwhere" j.val=(labelCell) := by
    let computed := originalStage1Exec rest 256 trace.s0
    have identified : (originalStage1Exec rest 256 trace.s0).val=trace.s1 := Option.some.inj (computed.property.symm.trans trace.h1)
    have word : (originalStage1Exec rest 256 trace.s0).val.mem "vwhere" j.val =
        (labelCell) := verify_original_1 rest 256 (by decide) trace.s0 (output_0) dependency_1_1 j
    exact transport_cell (originalStage1Exec rest 256 trace.s0).val trace.s1
      "vwhere" j.val (labelCell) identified word
  have dependency_2_0 (j : Fin 256) :
      trace.s1.mem "vge" j.val=(activeCell) := by
    rw [original_frame_1 rest seed trace "vge" j.val (Or.inl (by decide))]
    exact output_0 j
  have output_2 (j : Fin 256) :
      trace.s2.mem "vwhere_1" j.val=(labelCell) := by
    let computed := originalStage2Exec rest 256 trace.s1
    have identified : (originalStage2Exec rest 256 trace.s1).val=trace.s2 := Option.some.inj (computed.property.symm.trans trace.h2)
    have word : (originalStage2Exec rest 256 trace.s1).val.mem "vwhere_1" j.val =
        (labelCell) := verify_original_2 rest 256 (by decide) trace.s1 dependency_2_0 (output_1) j
    exact transport_cell (originalStage2Exec rest 256 trace.s1).val trace.s2
      "vwhere_1" j.val (labelCell) identified word
  have dependency_3_0 (j : Fin 262144) :
      trace.s2.mem "input0" j.val=(posStorage) := by
    rw [original_frame_2 rest seed trace "input0" j.val (Or.inl (by decide)),
      original_frame_1 rest seed trace "input0" j.val (Or.inl (by decide)),
      original_frame_0 rest seed trace "input0" j.val (Or.inl (by decide))]
    exact input.logits j
  have output_3 (j : Fin 262144) :
      trace.s3.mem "vto_copy" j.val=(zeroCell) := by
    let computed := originalStage3Exec rest 262144 trace.s2
    have identified : (originalStage3Exec rest 262144 trace.s2).val=trace.s3 := Option.some.inj (computed.property.symm.trans trace.h3)
    have word : (originalStage3Exec rest 262144 trace.s2).val.mem "vto_copy" j.val =
        (zeroCell) := verify_original_3 rest 262144 (by decide) trace.s2 dependency_3_0 j
    exact transport_cell (originalStage3Exec rest 262144 trace.s2).val trace.s3
      "vto_copy" j.val (zeroCell) identified word
  have output_4 (j : Fin 256) :
      trace.s4.mem "vmax_1_value" j.val=(zeroCell) := by
    let computed := originalStage4Exec rest 256 trace.s3
    have identified : (originalStage4Exec rest 256 trace.s3).val=trace.s4 := Option.some.inj (computed.property.symm.trans trace.h4)
    have word : (originalStage4Exec rest 256 trace.s3).val.mem "vmax_1_value" j.val =
        (zeroCell) := verify_original_4 rest 256 (by decide) trace.s3 (output_3) j
    exact transport_cell (originalStage4Exec rest 256 trace.s3).val trace.s4
      "vmax_1_value" j.val (zeroCell) identified word
  have dependency_5_0 (j : Fin 262144) :
      trace.s4.mem "vto_copy" j.val=(zeroCell) := by
    rw [original_frame_4 rest seed trace "vto_copy" j.val (Or.inl (by decide))]
    exact output_3 j
  have output_5 (j : Fin 256) :
      trace.s5.mem "vmax_1_index" j.val=(labelCell) := by
    let computed := originalStage5Exec rest 256 trace.s4
    have identified : (originalStage5Exec rest 256 trace.s4).val=trace.s5 := Option.some.inj (computed.property.symm.trans trace.h5)
    have word : (originalStage5Exec rest 256 trace.s4).val.mem "vmax_1_index" j.val =
        (labelCell) := verify_original_5 rest 256 (by decide) trace.s4 dependency_5_0 j
    exact transport_cell (originalStage5Exec rest 256 trace.s4).val trace.s5
      "vmax_1_index" j.val (labelCell) identified word
  have dependency_6_0 (j : Fin 262144) :
      trace.s5.mem "vto_copy" j.val=(zeroCell) := by
    rw [original_frame_5 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "vto_copy" j.val (Or.inl (by decide))]
    exact output_3 j
  have dependency_6_1 (j : Fin 256) :
      trace.s5.mem "vmax_1_value" j.val=(zeroCell) := by
    rw [original_frame_5 rest seed trace "vmax_1_value" j.val (Or.inl (by decide))]
    exact output_4 j
  have output_6 (j : Fin 262144) :
      trace.s6.mem "vsub" j.val=(zeroCell) := by
    let computed := originalStage6Exec rest 262144 trace.s5
    have identified : (originalStage6Exec rest 262144 trace.s5).val=trace.s6 := Option.some.inj (computed.property.symm.trans trace.h6)
    have word : (originalStage6Exec rest 262144 trace.s5).val.mem "vsub" j.val =
        (zeroCell) := verify_original_6 rest 262144 (by decide) trace.s5 dependency_6_0 dependency_6_1 j
    exact transport_cell (originalStage6Exec rest 262144 trace.s5).val trace.s6
      "vsub" j.val (zeroCell) identified word
  have output_7 (j : Fin 262144) :
      trace.s7.mem "vexp" j.val=(oneCell) := by
    let computed := originalStage7Exec rest 262144 trace.s6
    have identified : (originalStage7Exec rest 262144 trace.s6).val=trace.s7 := Option.some.inj (computed.property.symm.trans trace.h7)
    have word : (originalStage7Exec rest 262144 trace.s6).val.mem "vexp" j.val =
        (oneCell) := verify_original_7 rest 262144 (by decide) trace.s6 (output_6) j
    exact transport_cell (originalStage7Exec rest 262144 trace.s6).val trace.s7
      "vexp" j.val (oneCell) identified word
  have output_8 (j : Fin 256) :
      trace.s8.mem "vsum_1" j.val=(countCell) := by
    let computed := originalStage8Exec rest 256 trace.s7
    have identified : (originalStage8Exec rest 256 trace.s7).val=trace.s8 := Option.some.inj (computed.property.symm.trans trace.h8)
    have word : (originalStage8Exec rest 256 trace.s7).val.mem "vsum_1" j.val =
        (countCell) := verify_original_8 rest 256 (by decide) trace.s7 (output_7) j
    exact transport_cell (originalStage8Exec rest 256 trace.s7).val trace.s8
      "vsum_1" j.val (countCell) identified word
  have dependency_9_0 (j : Fin 256) :
      trace.s8.mem "input1" j.val=(negStorage) := by
    rw [original_frame_8 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_3 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_2 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_1 rest seed trace "input1" j.val (Or.inl (by decide)),
      original_frame_0 rest seed trace "input1" j.val (Or.inl (by decide))]
    exact input.upstream j
  have output_9 (j : Fin 256) :
      trace.s9.mem "vto_copy_1" j.val=(negativeZeroCell) := by
    let computed := originalStage9Exec rest 256 trace.s8
    have identified : (originalStage9Exec rest 256 trace.s8).val=trace.s9 := Option.some.inj (computed.property.symm.trans trace.h9)
    have word : (originalStage9Exec rest 256 trace.s8).val.mem "vto_copy_1" j.val =
        (negativeZeroCell) := verify_original_9 rest 256 (by decide) trace.s8 dependency_9_0 j
    exact transport_cell (originalStage9Exec rest 256 trace.s8).val trace.s9
      "vto_copy_1" j.val (negativeZeroCell) identified word
  have dependency_10_0 (j : Fin 256) :
      trace.s9.mem "vge" j.val=(activeCell) := by
    rw [original_frame_9 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_3 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_2 rest seed trace "vge" j.val (Or.inl (by decide)),
      original_frame_1 rest seed trace "vge" j.val (Or.inl (by decide))]
    exact output_0 j
  have output_10 (j : Fin 256) :
      trace.s10.mem "vwhere_3" j.val=(negativeZeroCell) := by
    let computed := originalStage10Exec rest 256 trace.s9
    have identified : (originalStage10Exec rest 256 trace.s9).val=trace.s10 := Option.some.inj (computed.property.symm.trans trace.h10)
    have word : (originalStage10Exec rest 256 trace.s9).val.mem "vwhere_3" j.val =
        (negativeZeroCell) := verify_original_10 rest 256 (by decide) trace.s9 dependency_10_0 (output_9) j
    exact transport_cell (originalStage10Exec rest 256 trace.s9).val trace.s10
      "vwhere_3" j.val (negativeZeroCell) identified word
  have output_11 (j : Fin 256) :
      trace.s11.mem "vneg_1" j.val=(zeroCell) := by
    let computed := originalStage11Exec rest 256 trace.s10
    have identified : (originalStage11Exec rest 256 trace.s10).val=trace.s11 := Option.some.inj (computed.property.symm.trans trace.h11)
    have word : (originalStage11Exec rest 256 trace.s10).val.mem "vneg_1" j.val =
        (zeroCell) := verify_original_11 rest 256 (by decide) trace.s10 (output_10) j
    exact transport_cell (originalStage11Exec rest 256 trace.s10).val trace.s11
      "vneg_1" j.val (zeroCell) identified word
  have output_12 (j : Fin 256) :
      trace.s12.mem "vneg_2" j.val=(negativeZeroCell) := by
    let computed := originalStage12Exec rest 256 trace.s11
    have identified : (originalStage12Exec rest 256 trace.s11).val=trace.s12 := Option.some.inj (computed.property.symm.trans trace.h12)
    have word : (originalStage12Exec rest 256 trace.s11).val.mem "vneg_2" j.val =
        (negativeZeroCell) := verify_original_12 rest 256 (by decide) trace.s11 (output_11) j
    exact transport_cell (originalStage12Exec rest 256 trace.s11).val trace.s12
      "vneg_2" j.val (negativeZeroCell) identified word
  have dependency_13_0 (j : Fin 262144) :
      trace.s12.mem "vto_copy" j.val=(zeroCell) := by
    rw [original_frame_12 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "vto_copy" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "vto_copy" j.val (Or.inl (by decide))]
    exact output_3 j
  have dependency_13_1 (j : Fin 256) :
      trace.s12.mem "vmax_1_value" j.val=(zeroCell) := by
    rw [original_frame_12 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "vmax_1_value" j.val (Or.inl (by decide))]
    exact output_4 j
  have output_13 (j : Fin 262144) :
      trace.s13.mem "vsub_3" j.val=(zeroCell) := by
    let computed := originalStage13Exec rest 262144 trace.s12
    have identified : (originalStage13Exec rest 262144 trace.s12).val=trace.s13 := Option.some.inj (computed.property.symm.trans trace.h13)
    have word : (originalStage13Exec rest 262144 trace.s12).val.mem "vsub_3" j.val =
        (zeroCell) := verify_original_13 rest 262144 (by decide) trace.s12 dependency_13_0 dependency_13_1 j
    exact transport_cell (originalStage13Exec rest 262144 trace.s12).val trace.s13
      "vsub_3" j.val (zeroCell) identified word
  have output_14 (j : Fin 262144) :
      trace.s14.mem "vexp_1" j.val=(oneCell) := by
    let computed := originalStage14Exec rest 262144 trace.s13
    have identified : (originalStage14Exec rest 262144 trace.s13).val=trace.s14 := Option.some.inj (computed.property.symm.trans trace.h14)
    have word : (originalStage14Exec rest 262144 trace.s13).val.mem "vexp_1" j.val =
        (oneCell) := verify_original_14 rest 262144 (by decide) trace.s13 (output_13) j
    exact transport_cell (originalStage14Exec rest 262144 trace.s13).val trace.s14
      "vexp_1" j.val (oneCell) identified word
  have dependency_15_0 (j : Fin 256) :
      trace.s14.mem "vneg_2" j.val=(negativeZeroCell) := by
    rw [original_frame_14 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vneg_2" j.val (Or.inl (by decide))]
    exact output_12 j
  have dependency_15_1 (j : Fin 256) :
      trace.s14.mem "vsum_1" j.val=(countCell) := by
    rw [original_frame_14 rest seed trace "vsum_1" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vsum_1" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vsum_1" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vsum_1" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vsum_1" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vsum_1" j.val (Or.inl (by decide))]
    exact output_8 j
  have output_15 (j : Fin 256) :
      trace.s15.mem "vdiv" j.val=(negativeZeroCell) := by
    let computed := originalStage15Exec rest 256 trace.s14
    have identified : (originalStage15Exec rest 256 trace.s14).val=trace.s15 := Option.some.inj (computed.property.symm.trans trace.h15)
    have word : (originalStage15Exec rest 256 trace.s14).val.mem "vdiv" j.val =
        (negativeZeroCell) := verify_original_15 rest 256 (by decide) trace.s14 dependency_15_0 dependency_15_1 j
    exact transport_cell (originalStage15Exec rest 256 trace.s14).val trace.s15
      "vdiv" j.val (negativeZeroCell) identified word
  have dependency_16_1 (j : Fin 262144) :
      trace.s15.mem "vexp_1" j.val=(oneCell) := by
    rw [original_frame_15 rest seed trace "vexp_1" j.val (Or.inl (by decide))]
    exact output_14 j
  have output_16 (j : Fin 262144) :
      trace.s16.mem "vmul" j.val=(negativeZeroCell) := by
    let computed := originalStage16Exec rest 262144 trace.s15
    have identified : (originalStage16Exec rest 262144 trace.s15).val=trace.s16 := Option.some.inj (computed.property.symm.trans trace.h16)
    have word : (originalStage16Exec rest 262144 trace.s15).val.mem "vmul" j.val =
        (negativeZeroCell) := verify_original_16 rest 262144 (by decide) trace.s15 (output_15) dependency_16_1 j
    exact transport_cell (originalStage16Exec rest 262144 trace.s15).val trace.s16
      "vmul" j.val (negativeZeroCell) identified word
  have output_17 (j : Fin 262144) :
      trace.s17.mem "vneg_3" j.val=(zeroCell) := by
    let computed := originalStage17Exec rest 262144 trace.s16
    have identified : (originalStage17Exec rest 262144 trace.s16).val=trace.s17 := Option.some.inj (computed.property.symm.trans trace.h17)
    have word : (originalStage17Exec rest 262144 trace.s16).val.mem "vneg_3" j.val =
        (zeroCell) := verify_original_17 rest 262144 (by decide) trace.s16 (output_16) j
    exact transport_cell (originalStage17Exec rest 262144 trace.s16).val trace.s17
      "vneg_3" j.val (zeroCell) identified word
  have output_18 (j : Fin 256) :
      trace.s18.mem "vsum_2" j.val=(zeroCell) := by
    let computed := originalStage18Exec rest 256 trace.s17
    have identified : (originalStage18Exec rest 256 trace.s17).val=trace.s18 := Option.some.inj (computed.property.symm.trans trace.h18)
    have word : (originalStage18Exec rest 256 trace.s17).val.mem "vsum_2" j.val =
        (zeroCell) := verify_original_18 rest 256 (by decide) trace.s17 (output_17) j
    exact transport_cell (originalStage18Exec rest 256 trace.s17).val trace.s18
      "vsum_2" j.val (zeroCell) identified word
  have dependency_19_0 (j : Fin 256) :
      trace.s18.mem "vneg_2" j.val=(negativeZeroCell) := by
    rw [original_frame_18 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vneg_2" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vneg_2" j.val (Or.inl (by decide))]
    exact output_12 j
  have output_19 (j : Fin 256) :
      trace.s19.mem "vadd" j.val=(zeroCell) := by
    let computed := originalStage19Exec rest 256 trace.s18
    have identified : (originalStage19Exec rest 256 trace.s18).val=trace.s19 := Option.some.inj (computed.property.symm.trans trace.h19)
    have word : (originalStage19Exec rest 256 trace.s18).val.mem "vadd" j.val =
        (zeroCell) := verify_original_19 rest 256 (by decide) trace.s18 dependency_19_0 (output_18) j
    exact transport_cell (originalStage19Exec rest 256 trace.s18).val trace.s19
      "vadd" j.val (zeroCell) identified word
  have dependency_20_0 (j : Fin 262144) :
      trace.s19.mem "vneg_3" j.val=(zeroCell) := by
    rw [original_frame_19 rest seed trace "vneg_3" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vneg_3" j.val (Or.inl (by decide))]
    exact output_17 j
  have output_20 (j : Fin 262144) :
      trace.s20.mem "vneg_4" j.val=(negativeZeroCell) := by
    let computed := originalStage20Exec rest 262144 trace.s19
    have identified : (originalStage20Exec rest 262144 trace.s19).val=trace.s20 := Option.some.inj (computed.property.symm.trans trace.h20)
    have word : (originalStage20Exec rest 262144 trace.s19).val.mem "vneg_4" j.val =
        (negativeZeroCell) := verify_original_20 rest 262144 (by decide) trace.s19 dependency_20_0 j
    exact transport_cell (originalStage20Exec rest 262144 trace.s19).val trace.s20
      "vneg_4" j.val (negativeZeroCell) identified word
  have dependency_21_0 (j : Fin 256) :
      trace.s20.mem "vneg_1" j.val=(zeroCell) := by
    rw [original_frame_20 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_19 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vneg_1" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vneg_1" j.val (Or.inl (by decide))]
    exact output_11 j
  have output_21 (j : Fin 256) :
      trace.s21.mem "vscatter_add" j.val=(zeroCell) := by
    let computed := originalStage21Exec rest 256 trace.s20
    have identified : (originalStage21Exec rest 256 trace.s20).val=trace.s21 := Option.some.inj (computed.property.symm.trans trace.h21)
    have word : (originalStage21Exec rest 256 trace.s20).val.mem "vscatter_add" j.val =
        (zeroCell) := verify_original_21 rest 256 (by decide) trace.s20 dependency_21_0 j
    exact transport_cell (originalStage21Exec rest 256 trace.s20).val trace.s21
      "vscatter_add" j.val (zeroCell) identified word
  have dependency_22_0 (j : Fin 262144) :
      trace.s21.mem "vneg_4" j.val=(negativeZeroCell) := by
    rw [original_frame_21 rest seed trace "vneg_4" j.val (Or.inl (by decide))]
    exact output_20 j
  have dependency_22_1 (j : Fin 256) :
      trace.s21.mem "vwhere_1" j.val=(labelCell) := by
    rw [original_frame_21 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_20 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_19 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_3 rest seed trace "vwhere_1" j.val (Or.inl (by decide))]
    exact output_2 j
  have output_22 (j : Fin 256) :
      trace.s22.mem "vgather_1" j.val=(negativeZeroCell) := by
    let computed := originalStage22Exec rest 256 trace.s21
    have identified : (originalStage22Exec rest 256 trace.s21).val=trace.s22 := Option.some.inj (computed.property.symm.trans trace.h22)
    have word : (originalStage22Exec rest 256 trace.s21).val.mem "vgather_1" j.val =
        (negativeZeroCell) := verify_original_22 rest trace.s21 dependency_22_0 dependency_22_1 j
    exact transport_cell (originalStage22Exec rest 256 trace.s21).val trace.s22
      "vgather_1" j.val (negativeZeroCell) identified word
  have dependency_23_0 (j : Fin 256) :
      trace.s22.mem "vscatter_add" j.val=(zeroCell) := by
    rw [original_frame_22 rest seed trace "vscatter_add" j.val (Or.inl (by decide))]
    exact output_21 j
  have output_23 (j : Fin 256) :
      trace.s23.mem "vadd_1" j.val=(zeroCell) := by
    let computed := originalStage23Exec rest 256 trace.s22
    have identified : (originalStage23Exec rest 256 trace.s22).val=trace.s23 := Option.some.inj (computed.property.symm.trans trace.h23)
    have word : (originalStage23Exec rest 256 trace.s22).val.mem "vadd_1" j.val =
        (zeroCell) := verify_original_23 rest 256 (by decide) trace.s22 dependency_23_0 (output_22) j
    exact transport_cell (originalStage23Exec rest 256 trace.s22).val trace.s23
      "vadd_1" j.val (zeroCell) identified word
  have dependency_24_0 (j : Fin 262144) :
      trace.s23.mem "vneg_4" j.val=(negativeZeroCell) := by
    rw [original_frame_23 rest seed trace "vneg_4" j.val (Or.inl (by decide)),
      original_frame_22 rest seed trace "vneg_4" j.val (Or.inl (by decide)),
      original_frame_21 rest seed trace "vneg_4" j.val (Or.inl (by decide))]
    exact output_20 j
  have output_24 (j : Fin 262144) :
      trace.s24.mem "vadd_2" j.val=(zeroCell) := by
    let computed := originalStage24Exec rest 262144 trace.s23
    have identified : (originalStage24Exec rest 262144 trace.s23).val=trace.s24 := Option.some.inj (computed.property.symm.trans trace.h24)
    have word : (originalStage24Exec rest 262144 trace.s23).val.mem "vadd_2" j.val =
        (zeroCell) := verify_original_24 rest 262144 (by decide) trace.s23 dependency_24_0 j
    exact transport_cell (originalStage24Exec rest 262144 trace.s23).val trace.s24
      "vadd_2" j.val (zeroCell) identified word
  have dependency_25_1 (j : Fin 256) :
      trace.s24.mem "vwhere_1" j.val=(labelCell) := by
    rw [original_frame_24 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_23 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_22 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_21 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_20 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_19 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_5 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_4 rest seed trace "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_3 rest seed trace "vwhere_1" j.val (Or.inl (by decide))]
    exact output_2 j
  have dependency_25_2 (j : Fin 256) :
      trace.s24.mem "vadd_1" j.val=(zeroCell) := by
    rw [original_frame_24 rest seed trace "vadd_1" j.val (Or.inl (by decide))]
    exact output_23 j
  have output_25 (j : Fin 262144) :
      trace.s25.mem "vscatter" j.val=(zeroCell) := by
    let computed := originalStage25Exec rest 262144 trace.s24
    have identified : (originalStage25Exec rest 262144 trace.s24).val=trace.s25 := Option.some.inj (computed.property.symm.trans trace.h25)
    have word : (originalStage25Exec rest 262144 trace.s24).val.mem "vscatter" j.val =
        (zeroCell) := verify_original_25 rest 262144 (by decide) trace.s24 (output_24) dependency_25_1 dependency_25_2 j
    exact transport_cell (originalStage25Exec rest 262144 trace.s24).val trace.s25
      "vscatter" j.val (zeroCell) identified word
  have dependency_26_1 (j : Fin 256) :
      trace.s25.mem "vmax_1_index" j.val=(labelCell) := by
    rw [original_frame_25 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_24 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_23 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_22 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_21 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_20 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_19 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vmax_1_index" j.val (Or.inl (by decide))]
    exact output_5 j
  have output_26 (j : Fin 256) :
      trace.s26.mem "vgather_2" j.val=(zeroCell) := by
    let computed := originalStage26Exec rest 256 trace.s25
    have identified : (originalStage26Exec rest 256 trace.s25).val=trace.s26 := Option.some.inj (computed.property.symm.trans trace.h26)
    have word : (originalStage26Exec rest 256 trace.s25).val.mem "vgather_2" j.val =
        (zeroCell) := verify_original_26 rest trace.s25 (output_25) dependency_26_1 j
    exact transport_cell (originalStage26Exec rest 256 trace.s25).val trace.s26
      "vgather_2" j.val (zeroCell) identified word
  have dependency_27_1 (j : Fin 256) :
      trace.s26.mem "vadd" j.val=(zeroCell) := by
    rw [original_frame_26 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_25 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_24 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_23 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_22 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_21 rest seed trace "vadd" j.val (Or.inl (by decide)),
      original_frame_20 rest seed trace "vadd" j.val (Or.inl (by decide))]
    exact output_19 j
  have output_27 (j : Fin 256) :
      trace.s27.mem "vadd_3" j.val=(zeroCell) := by
    let computed := originalStage27Exec rest 256 trace.s26
    have identified : (originalStage27Exec rest 256 trace.s26).val=trace.s27 := Option.some.inj (computed.property.symm.trans trace.h27)
    have word : (originalStage27Exec rest 256 trace.s26).val.mem "vadd_3" j.val =
        (zeroCell) := verify_original_27 rest 256 (by decide) trace.s26 (output_26) dependency_27_1 j
    exact transport_cell (originalStage27Exec rest 256 trace.s26).val trace.s27
      "vadd_3" j.val (zeroCell) identified word
  have dependency_28_0 (j : Fin 262144) :
      trace.s27.mem "vscatter" j.val=(zeroCell) := by
    rw [original_frame_27 rest seed trace "vscatter" j.val (Or.inl (by decide)),
      original_frame_26 rest seed trace "vscatter" j.val (Or.inl (by decide))]
    exact output_25 j
  have output_28 (j : Fin 262144) :
      trace.s28.mem "vadd_4" j.val=(zeroCell) := by
    let computed := originalStage28Exec rest 262144 trace.s27
    have identified : (originalStage28Exec rest 262144 trace.s27).val=trace.s28 := Option.some.inj (computed.property.symm.trans trace.h28)
    have word : (originalStage28Exec rest 262144 trace.s27).val.mem "vadd_4" j.val =
        (zeroCell) := verify_original_28 rest 262144 (by decide) trace.s27 dependency_28_0 j
    exact transport_cell (originalStage28Exec rest 262144 trace.s27).val trace.s28
      "vadd_4" j.val (zeroCell) identified word
  have dependency_29_1 (j : Fin 256) :
      trace.s28.mem "vmax_1_index" j.val=(labelCell) := by
    rw [original_frame_28 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_27 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_26 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_25 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_24 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_23 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_22 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_21 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_20 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_19 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_18 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_17 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_16 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_15 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_14 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_13 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_12 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_11 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_10 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_9 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_8 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_7 rest seed trace "vmax_1_index" j.val (Or.inl (by decide)),
      original_frame_6 rest seed trace "vmax_1_index" j.val (Or.inl (by decide))]
    exact output_5 j
  have dependency_29_2 (j : Fin 256) :
      trace.s28.mem "vadd_3" j.val=(zeroCell) := by
    rw [original_frame_28 rest seed trace "vadd_3" j.val (Or.inl (by decide))]
    exact output_27 j
  have output_29 (j : Fin 262144) :
      trace.s29.mem "vscatter_1" j.val=(zeroCell) := by
    let computed := originalStage29Exec rest 262144 trace.s28
    have identified : (originalStage29Exec rest 262144 trace.s28).val=trace.s29 := Option.some.inj (computed.property.symm.trans trace.h29)
    have word : (originalStage29Exec rest 262144 trace.s28).val.mem "vscatter_1" j.val =
        (zeroCell) := verify_original_29 rest 262144 (by decide) trace.s28 (output_28) dependency_29_1 dependency_29_2 j
    exact transport_cell (originalStage29Exec rest 262144 trace.s28).val trace.s29
      "vscatter_1" j.val (zeroCell) identified word
  have output_30 (j : Fin 262144) :
      trace.s30.mem "vto_copy_2" j.val=(posStorage) := by
    let computed := originalStage30Exec rest 262144 trace.s29
    have identified : (originalStage30Exec rest 262144 trace.s29).val=trace.s30 := Option.some.inj (computed.property.symm.trans trace.h30)
    have word : (originalStage30Exec rest 262144 trace.s29).val.mem "vto_copy_2" j.val =
        (posStorage) := verify_original_30 rest 262144 (by decide) trace.s29 (output_29) j
    exact transport_cell (originalStage30Exec rest 262144 trace.s29).val trace.s30
      "vto_copy_2" j.val (posStorage) identified word
  have output_31 (j : Fin 262144) :
      trace.s31.mem "out" j.val=(posStorage) := by
    let computed := originalStage31Exec rest 262144 trace.s30
    have identified : (originalStage31Exec rest 262144 trace.s30).val=trace.s31 := Option.some.inj (computed.property.symm.trans trace.h31)
    have word : (originalStage31Exec rest 262144 trace.s30).val.mem "out" j.val =
        (posStorage) := verify_original_31 rest 262144 (by decide) trace.s30 (output_30) j
    exact transport_cell (originalStage31Exec rest 262144 trace.s30).val trace.s31
      "out" j.val (posStorage) identified word
  exact ⟨dependency_22_1, dependency_26_1, output_31⟩

theorem candidate_sample (rest : Algebra Carrier) (seed : State Carrier)
    (trace : CandidateTrace rest seed) (input : SampleInputs seed) :
    ∀ j : Fin 262144, trace.s20.mem "out" j.val=if j.val%1024=0 then posStorage else negStorage := by
  have output_0 (j : Fin 256) :
      trace.s0.mem "candidate_vge" j.val=(activeCell) := by
    let computed := candidateStage0Exec rest 256 seed
    have identified : (candidateStage0Exec rest 256 seed).val=trace.s0 := Option.some.inj (computed.property.symm.trans trace.h0)
    have word : (candidateStage0Exec rest 256 seed).val.mem "candidate_vge" j.val =
        (activeCell) := verify_candidate_0 rest 256 (by decide) seed (input.predicate) j
    exact transport_cell (candidateStage0Exec rest 256 seed).val trace.s0
      "candidate_vge" j.val (activeCell) identified word
  have dependency_1_1 (j : Fin 256) :
      trace.s0.mem "parameter0" j.val=(labelCell) := by
    rw [candidate_frame_0 rest seed trace "parameter0" j.val (Or.inl (by decide))]
    exact input.labels j
  have output_1 (j : Fin 256) :
      trace.s1.mem "candidate_vwhere" j.val=(labelCell) := by
    let computed := candidateStage1Exec rest 256 trace.s0
    have identified : (candidateStage1Exec rest 256 trace.s0).val=trace.s1 := Option.some.inj (computed.property.symm.trans trace.h1)
    have word : (candidateStage1Exec rest 256 trace.s0).val.mem "candidate_vwhere" j.val =
        (labelCell) := verify_candidate_1 rest 256 (by decide) trace.s0 (output_0) dependency_1_1 j
    exact transport_cell (candidateStage1Exec rest 256 trace.s0).val trace.s1
      "candidate_vwhere" j.val (labelCell) identified word
  have dependency_2_0 (j : Fin 262144) :
      trace.s1.mem "input0" j.val=(posStorage) := by
    rw [candidate_frame_1 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_0 rest seed trace "input0" j.val (Or.inl (by decide))]
    exact input.logits j
  have output_2 (j : Fin 262144) :
      trace.s2.mem "candidate_vto_copy" j.val=(zeroCell) := by
    let computed := candidateStage2Exec rest 262144 trace.s1
    have identified : (candidateStage2Exec rest 262144 trace.s1).val=trace.s2 := Option.some.inj (computed.property.symm.trans trace.h2)
    have word : (candidateStage2Exec rest 262144 trace.s1).val.mem "candidate_vto_copy" j.val =
        (zeroCell) := verify_candidate_2 rest 262144 (by decide) trace.s1 dependency_2_0 j
    exact transport_cell (candidateStage2Exec rest 262144 trace.s1).val trace.s2
      "candidate_vto_copy" j.val (zeroCell) identified word
  have output_3 (j : Fin 256) :
      trace.s3.mem "candidate_vmax_1_value" j.val=(zeroCell) := by
    let computed := candidateStage3Exec rest 256 trace.s2
    have identified : (candidateStage3Exec rest 256 trace.s2).val=trace.s3 := Option.some.inj (computed.property.symm.trans trace.h3)
    have word : (candidateStage3Exec rest 256 trace.s2).val.mem "candidate_vmax_1_value" j.val =
        (zeroCell) := verify_candidate_3 rest 256 (by decide) trace.s2 (output_2) j
    exact transport_cell (candidateStage3Exec rest 256 trace.s2).val trace.s3
      "candidate_vmax_1_value" j.val (zeroCell) identified word
  have dependency_4_0 (j : Fin 262144) :
      trace.s3.mem "candidate_vto_copy" j.val=(zeroCell) := by
    rw [candidate_frame_3 rest seed trace "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact output_2 j
  have output_4 (j : Fin 256) :
      trace.s4.mem "candidate_vmax_1_index" j.val=(labelCell) := by
    let computed := candidateStage4Exec rest 256 trace.s3
    have identified : (candidateStage4Exec rest 256 trace.s3).val=trace.s4 := Option.some.inj (computed.property.symm.trans trace.h4)
    have word : (candidateStage4Exec rest 256 trace.s3).val.mem "candidate_vmax_1_index" j.val =
        (labelCell) := verify_candidate_4 rest 256 (by decide) trace.s3 dependency_4_0 j
    exact transport_cell (candidateStage4Exec rest 256 trace.s3).val trace.s4
      "candidate_vmax_1_index" j.val (labelCell) identified word
  have dependency_5_0 (j : Fin 262144) :
      trace.s4.mem "candidate_vto_copy" j.val=(zeroCell) := by
    rw [candidate_frame_4 rest seed trace "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_3 rest seed trace "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact output_2 j
  have dependency_5_1 (j : Fin 256) :
      trace.s4.mem "candidate_vmax_1_value" j.val=(zeroCell) := by
    rw [candidate_frame_4 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact output_3 j
  have output_5 (j : Fin 262144) :
      trace.s5.mem "candidate_vsub" j.val=(zeroCell) := by
    let computed := candidateStage5Exec rest 262144 trace.s4
    have identified : (candidateStage5Exec rest 262144 trace.s4).val=trace.s5 := Option.some.inj (computed.property.symm.trans trace.h5)
    have word : (candidateStage5Exec rest 262144 trace.s4).val.mem "candidate_vsub" j.val =
        (zeroCell) := verify_candidate_5 rest 262144 (by decide) trace.s4 dependency_5_0 dependency_5_1 j
    exact transport_cell (candidateStage5Exec rest 262144 trace.s4).val trace.s5
      "candidate_vsub" j.val (zeroCell) identified word
  have output_6 (j : Fin 262144) :
      trace.s6.mem "candidate_vexp" j.val=(oneCell) := by
    let computed := candidateStage6Exec rest 262144 trace.s5
    have identified : (candidateStage6Exec rest 262144 trace.s5).val=trace.s6 := Option.some.inj (computed.property.symm.trans trace.h6)
    have word : (candidateStage6Exec rest 262144 trace.s5).val.mem "candidate_vexp" j.val =
        (oneCell) := verify_candidate_6 rest 262144 (by decide) trace.s5 (output_5) j
    exact transport_cell (candidateStage6Exec rest 262144 trace.s5).val trace.s6
      "candidate_vexp" j.val (oneCell) identified word
  have output_7 (j : Fin 256) :
      trace.s7.mem "candidate_vsum_1" j.val=(countCell) := by
    let computed := candidateStage7Exec rest 256 trace.s6
    have identified : (candidateStage7Exec rest 256 trace.s6).val=trace.s7 := Option.some.inj (computed.property.symm.trans trace.h7)
    have word : (candidateStage7Exec rest 256 trace.s6).val.mem "candidate_vsum_1" j.val =
        (countCell) := verify_candidate_7 rest 256 (by decide) trace.s6 (output_6) j
    exact transport_cell (candidateStage7Exec rest 256 trace.s6).val trace.s7
      "candidate_vsum_1" j.val (countCell) identified word
  have dependency_8_0 (j : Fin 256) :
      trace.s7.mem "input1" j.val=(negStorage) := by
    rw [candidate_frame_7 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_6 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_5 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_4 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_3 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_2 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_1 rest seed trace "input1" j.val (Or.inl (by decide)),
      candidate_frame_0 rest seed trace "input1" j.val (Or.inl (by decide))]
    exact input.upstream j
  have output_8 (j : Fin 256) :
      trace.s8.mem "candidate_vto_copy_1" j.val=(negativeZeroCell) := by
    let computed := candidateStage8Exec rest 256 trace.s7
    have identified : (candidateStage8Exec rest 256 trace.s7).val=trace.s8 := Option.some.inj (computed.property.symm.trans trace.h8)
    have word : (candidateStage8Exec rest 256 trace.s7).val.mem "candidate_vto_copy_1" j.val =
        (negativeZeroCell) := verify_candidate_8 rest 256 (by decide) trace.s7 dependency_8_0 j
    exact transport_cell (candidateStage8Exec rest 256 trace.s7).val trace.s8
      "candidate_vto_copy_1" j.val (negativeZeroCell) identified word
  have dependency_9_0 (j : Fin 262144) :
      trace.s8.mem "input0" j.val=(posStorage) := by
    rw [candidate_frame_8 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_7 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_6 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_5 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_4 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_3 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_2 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_1 rest seed trace "input0" j.val (Or.inl (by decide)),
      candidate_frame_0 rest seed trace "input0" j.val (Or.inl (by decide))]
    exact input.logits j
  have output_9 (j : Fin 262144) :
      trace.s9.mem "candidate_vto_copy_2" j.val=(zeroCell) := by
    let computed := candidateStage9Exec rest 262144 trace.s8
    have identified : (candidateStage9Exec rest 262144 trace.s8).val=trace.s9 := Option.some.inj (computed.property.symm.trans trace.h9)
    have word : (candidateStage9Exec rest 262144 trace.s8).val.mem "candidate_vto_copy_2" j.val =
        (zeroCell) := verify_candidate_9 rest 262144 (by decide) trace.s8 dependency_9_0 j
    exact transport_cell (candidateStage9Exec rest 262144 trace.s8).val trace.s9
      "candidate_vto_copy_2" j.val (zeroCell) identified word
  have dependency_10_1 (j : Fin 256) :
      trace.s9.mem "candidate_vmax_1_value" j.val=(zeroCell) := by
    rw [candidate_frame_9 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_8 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_7 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_6 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_5 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_4 rest seed trace "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact output_3 j
  have output_10 (j : Fin 262144) :
      trace.s10.mem "candidate_vsub_3" j.val=(zeroCell) := by
    let computed := candidateStage10Exec rest 262144 trace.s9
    have identified : (candidateStage10Exec rest 262144 trace.s9).val=trace.s10 := Option.some.inj (computed.property.symm.trans trace.h10)
    have word : (candidateStage10Exec rest 262144 trace.s9).val.mem "candidate_vsub_3" j.val =
        (zeroCell) := verify_candidate_10 rest 262144 (by decide) trace.s9 (output_9) dependency_10_1 j
    exact transport_cell (candidateStage10Exec rest 262144 trace.s9).val trace.s10
      "candidate_vsub_3" j.val (zeroCell) identified word
  have output_11 (j : Fin 262144) :
      trace.s11.mem "candidate_vexp_1" j.val=(oneCell) := by
    let computed := candidateStage11Exec rest 262144 trace.s10
    have identified : (candidateStage11Exec rest 262144 trace.s10).val=trace.s11 := Option.some.inj (computed.property.symm.trans trace.h11)
    have word : (candidateStage11Exec rest 262144 trace.s10).val.mem "candidate_vexp_1" j.val =
        (oneCell) := verify_candidate_11 rest 262144 (by decide) trace.s10 (output_10) j
    exact transport_cell (candidateStage11Exec rest 262144 trace.s10).val trace.s11
      "candidate_vexp_1" j.val (oneCell) identified word
  have dependency_12_1 (j : Fin 256) :
      trace.s11.mem "candidate_vsum_1" j.val=(countCell) := by
    rw [candidate_frame_11 rest seed trace "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_10 rest seed trace "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_9 rest seed trace "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_8 rest seed trace "candidate_vsum_1" j.val (Or.inl (by decide))]
    exact output_7 j
  have output_12 (j : Fin 262144) :
      trace.s12.mem "candidate_vdiv" j.val=(probabilityCell) := by
    let computed := candidateStage12Exec rest 262144 trace.s11
    have identified : (candidateStage12Exec rest 262144 trace.s11).val=trace.s12 := Option.some.inj (computed.property.symm.trans trace.h12)
    have word : (candidateStage12Exec rest 262144 trace.s11).val.mem "candidate_vdiv" j.val =
        (probabilityCell) := verify_candidate_12 rest 262144 (by decide) trace.s11 (output_11) dependency_12_1 j
    exact transport_cell (candidateStage12Exec rest 262144 trace.s11).val trace.s12
      "candidate_vdiv" j.val (probabilityCell) identified word
  have dependency_13_0 (j : Fin 256) :
      trace.s12.mem "candidate_vwhere" j.val=(labelCell) := by
    rw [candidate_frame_12 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_11 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_10 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_9 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_8 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_7 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_6 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_5 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_4 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_3 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_2 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide))]
    exact output_1 j
  have output_13 (j : Fin 262144) :
      trace.s13.mem "candidate_veq" j.val=(Cell.mk .bool (decide (j.val%1024=0))) := by
    let computed := candidateStage13Exec rest 262144 trace.s12
    have identified : (candidateStage13Exec rest 262144 trace.s12).val=trace.s13 := Option.some.inj (computed.property.symm.trans trace.h13)
    have word : (candidateStage13Exec rest 262144 trace.s12).val.mem "candidate_veq" j.val =
        (Cell.mk .bool (decide (j.val%1024=0))) := verify_candidate_13 rest 262144 (by decide) trace.s12 dependency_13_0 j
    exact transport_cell (candidateStage13Exec rest 262144 trace.s12).val trace.s13
      "candidate_veq" j.val (Cell.mk .bool (decide (j.val%1024=0))) identified word
  have dependency_14_0 (j : Fin 262144) :
      trace.s13.mem "candidate_vdiv" j.val=(probabilityCell) := by
    rw [candidate_frame_13 rest seed trace "candidate_vdiv" j.val (Or.inl (by decide))]
    exact output_12 j
  have output_14 (j : Fin 262144) :
      trace.s14.mem "candidate_vsub_4" j.val=(deficitCell) := by
    let computed := candidateStage14Exec rest 262144 trace.s13
    have identified : (candidateStage14Exec rest 262144 trace.s13).val=trace.s14 := Option.some.inj (computed.property.symm.trans trace.h14)
    have word : (candidateStage14Exec rest 262144 trace.s13).val.mem "candidate_vsub_4" j.val =
        (deficitCell) := verify_candidate_14 rest 262144 (by decide) trace.s13 dependency_14_0 j
    exact transport_cell (candidateStage14Exec rest 262144 trace.s13).val trace.s14
      "candidate_vsub_4" j.val (deficitCell) identified word
  have dependency_15_0 (j : Fin 262144) :
      trace.s14.mem "candidate_veq" j.val=(Cell.mk .bool (decide (j.val%1024=0))) := by
    rw [candidate_frame_14 rest seed trace "candidate_veq" j.val (Or.inl (by decide))]
    exact output_13 j
  have dependency_15_2 (j : Fin 262144) :
      trace.s14.mem "candidate_vdiv" j.val=(probabilityCell) := by
    rw [candidate_frame_14 rest seed trace "candidate_vdiv" j.val (Or.inl (by decide)),
      candidate_frame_13 rest seed trace "candidate_vdiv" j.val (Or.inl (by decide))]
    exact output_12 j
  have output_15 (j : Fin 262144) :
      trace.s15.mem "candidate_vwhere_3" j.val=(if j.val%1024=0 then deficitCell else probabilityCell) := by
    let computed := candidateStage15Exec rest 262144 trace.s14
    have identified : (candidateStage15Exec rest 262144 trace.s14).val=trace.s15 := Option.some.inj (computed.property.symm.trans trace.h15)
    have word : (candidateStage15Exec rest 262144 trace.s14).val.mem "candidate_vwhere_3" j.val =
        (if j.val%1024=0 then deficitCell else probabilityCell) := verify_candidate_15 rest 262144 (by decide) trace.s14 dependency_15_0 (output_14) dependency_15_2 j
    exact transport_cell (candidateStage15Exec rest 262144 trace.s14).val trace.s15
      "candidate_vwhere_3" j.val (if j.val%1024=0 then deficitCell else probabilityCell) identified word
  have dependency_16_0 (j : Fin 256) :
      trace.s15.mem "candidate_vwhere" j.val=(labelCell) := by
    rw [candidate_frame_15 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_14 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_13 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_12 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_11 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_10 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_9 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_8 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_7 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_6 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_5 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_4 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_3 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_2 rest seed trace "candidate_vwhere" j.val (Or.inl (by decide))]
    exact output_1 j
  have output_16 (j : Fin 256) :
      trace.s16.mem "candidate_vne_1" j.val=(Cell.mk .bool Bool.true) := by
    let computed := candidateStage16Exec rest 256 trace.s15
    have identified : (candidateStage16Exec rest 256 trace.s15).val=trace.s16 := Option.some.inj (computed.property.symm.trans trace.h16)
    have word : (candidateStage16Exec rest 256 trace.s15).val.mem "candidate_vne_1" j.val =
        (Cell.mk .bool Bool.true) := verify_candidate_16 rest 256 (by decide) trace.s15 dependency_16_0 j
    exact transport_cell (candidateStage16Exec rest 256 trace.s15).val trace.s16
      "candidate_vne_1" j.val (Cell.mk .bool Bool.true) identified word
  have dependency_17_0 (j : Fin 262144) :
      trace.s16.mem "candidate_vwhere_3" j.val=(if j.val%1024=0 then deficitCell else probabilityCell) := by
    rw [candidate_frame_16 rest seed trace "candidate_vwhere_3" j.val (Or.inl (by decide))]
    exact output_15 j
  have dependency_17_1 (j : Fin 256) :
      trace.s16.mem "candidate_vto_copy_1" j.val=(negativeZeroCell) := by
    rw [candidate_frame_16 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_15 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_14 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_13 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_12 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_11 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_10 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide)),
      candidate_frame_9 rest seed trace "candidate_vto_copy_1" j.val (Or.inl (by decide))]
    exact output_8 j
  have output_17 (j : Fin 262144) :
      trace.s17.mem "candidate_vmul" j.val=(if j.val%1024=0 then zeroCell else negativeZeroCell) := by
    let computed := candidateStage17Exec rest 262144 trace.s16
    have identified : (candidateStage17Exec rest 262144 trace.s16).val=trace.s17 := Option.some.inj (computed.property.symm.trans trace.h17)
    have word : (candidateStage17Exec rest 262144 trace.s16).val.mem "candidate_vmul" j.val =
        (if j.val%1024=0 then zeroCell else negativeZeroCell) := verify_candidate_17 rest 262144 (by decide) trace.s16 dependency_17_0 dependency_17_1 j
    exact transport_cell (candidateStage17Exec rest 262144 trace.s16).val trace.s17
      "candidate_vmul" j.val (if j.val%1024=0 then zeroCell else negativeZeroCell) identified word
  have dependency_18_0 (j : Fin 256) :
      trace.s17.mem "candidate_vne_1" j.val=(Cell.mk .bool Bool.true) := by
    rw [candidate_frame_17 rest seed trace "candidate_vne_1" j.val (Or.inl (by decide))]
    exact output_16 j
  have output_18 (j : Fin 262144) :
      trace.s18.mem "candidate_vwhere_4" j.val=(if j.val%1024=0 then zeroCell else negativeZeroCell) := by
    let computed := candidateStage18Exec rest 262144 trace.s17
    have identified : (candidateStage18Exec rest 262144 trace.s17).val=trace.s18 := Option.some.inj (computed.property.symm.trans trace.h18)
    have word : (candidateStage18Exec rest 262144 trace.s17).val.mem "candidate_vwhere_4" j.val =
        (if j.val%1024=0 then zeroCell else negativeZeroCell) := verify_candidate_18 rest 262144 (by decide) trace.s17 dependency_18_0 (output_17) j
    exact transport_cell (candidateStage18Exec rest 262144 trace.s17).val trace.s18
      "candidate_vwhere_4" j.val (if j.val%1024=0 then zeroCell else negativeZeroCell) identified word
  have output_19 (j : Fin 262144) :
      trace.s19.mem "candidate_vto_copy_3" j.val=(if j.val%1024=0 then posStorage else negStorage) := by
    let computed := candidateStage19Exec rest 262144 trace.s18
    have identified : (candidateStage19Exec rest 262144 trace.s18).val=trace.s19 := Option.some.inj (computed.property.symm.trans trace.h19)
    have word : (candidateStage19Exec rest 262144 trace.s18).val.mem "candidate_vto_copy_3" j.val =
        (if j.val%1024=0 then posStorage else negStorage) := verify_candidate_19 rest 262144 (by decide) trace.s18 (output_18) j
    exact transport_cell (candidateStage19Exec rest 262144 trace.s18).val trace.s19
      "candidate_vto_copy_3" j.val (if j.val%1024=0 then posStorage else negStorage) identified word
  have output_20 (j : Fin 262144) :
      trace.s20.mem "out" j.val=(if j.val%1024=0 then posStorage else negStorage) := by
    let computed := candidateStage20Exec rest 262144 trace.s19
    have identified : (candidateStage20Exec rest 262144 trace.s19).val=trace.s20 := Option.some.inj (computed.property.symm.trans trace.h20)
    have word : (candidateStage20Exec rest 262144 trace.s19).val.mem "out" j.val =
        (if j.val%1024=0 then posStorage else negStorage) := verify_candidate_20 rest 262144 (by decide) trace.s19 (output_19) j
    exact transport_cell (candidateStage20Exec rest 262144 trace.s19).val trace.s20
      "out" j.val (if j.val%1024=0 then posStorage else negStorage) identified word
  exact output_20

#axiomsClean original_sample
#axiomsClean candidate_sample
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
