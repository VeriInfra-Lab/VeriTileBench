import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Sample
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Interface
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.SafeStages
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.GatherSafety

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

theorem original_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (cap : Capacity bounds)
    (seed : State Carrier) (stages : OriginalTrace rest seed)
    (sample : OriginalSample rest seed stages) :
    Safety.traceSafeList (model rest) bounds
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.Kernels.original.surfaceBody seed := by
  have bound_22 (j : Fin 256) :
      0≤(stages.s21.mem "vwhere_1" j.val).read .int ∧
        (stages.s21.mem "vwhere_1" j.val).read .int<1024 := by
    rw [sample.firstGather j]
    exact ⟨by decide,by decide⟩
  have bound_26 (j : Fin 256) :
      0≤(stages.s25.mem "vmax_1_index" j.val).read .int ∧
        (stages.s25.mem "vmax_1_index" j.val).read .int<1024 := by
    rw [sample.secondGather j]
    exact ⟨by decide,by decide⟩
  rw [original_stages]
  simp only [List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_0 rest bounds cap.parameter1 cap.vge seed,?_⟩
  intro state0 executed0
  have matched0 : state0=stages.s0 := Option.some.inj (executed0.symm.trans stages.h0)
  subst state0
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_1 rest bounds cap.vge cap.parameter0 cap.vwhere stages.s0,?_⟩
  intro state1 executed1
  have matched1 : state1=stages.s1 := Option.some.inj (executed1.symm.trans stages.h1)
  subst state1
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_2 rest bounds cap.vge cap.vwhere cap.vwhere_1 stages.s1,?_⟩
  intro state2 executed2
  have matched2 : state2=stages.s2 := Option.some.inj (executed2.symm.trans stages.h2)
  subst state2
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_3 rest bounds cap.input0 cap.vto_copy stages.s2,?_⟩
  intro state3 executed3
  have matched3 : state3=stages.s3 := Option.some.inj (executed3.symm.trans stages.h3)
  subst state3
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_4 rest bounds cap.vto_copy cap.vmax_1_value stages.s3,?_⟩
  intro state4 executed4
  have matched4 : state4=stages.s4 := Option.some.inj (executed4.symm.trans stages.h4)
  subst state4
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_5 rest bounds cap.vto_copy cap.vmax_1_index stages.s4,?_⟩
  intro state5 executed5
  have matched5 : state5=stages.s5 := Option.some.inj (executed5.symm.trans stages.h5)
  subst state5
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_6 rest bounds cap.vto_copy cap.vmax_1_value cap.vsub stages.s5,?_⟩
  intro state6 executed6
  have matched6 : state6=stages.s6 := Option.some.inj (executed6.symm.trans stages.h6)
  subst state6
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_7 rest bounds cap.vsub cap.vexp stages.s6,?_⟩
  intro state7 executed7
  have matched7 : state7=stages.s7 := Option.some.inj (executed7.symm.trans stages.h7)
  subst state7
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_8 rest bounds cap.vexp cap.vsum_1 stages.s7,?_⟩
  intro state8 executed8
  have matched8 : state8=stages.s8 := Option.some.inj (executed8.symm.trans stages.h8)
  subst state8
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_9 rest bounds cap.input1 cap.vto_copy_1 stages.s8,?_⟩
  intro state9 executed9
  have matched9 : state9=stages.s9 := Option.some.inj (executed9.symm.trans stages.h9)
  subst state9
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_10 rest bounds cap.vge cap.vto_copy_1 cap.vwhere_3 stages.s9,?_⟩
  intro state10 executed10
  have matched10 : state10=stages.s10 := Option.some.inj (executed10.symm.trans stages.h10)
  subst state10
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_11 rest bounds cap.vwhere_3 cap.vneg_1 stages.s10,?_⟩
  intro state11 executed11
  have matched11 : state11=stages.s11 := Option.some.inj (executed11.symm.trans stages.h11)
  subst state11
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_12 rest bounds cap.vneg_1 cap.vneg_2 stages.s11,?_⟩
  intro state12 executed12
  have matched12 : state12=stages.s12 := Option.some.inj (executed12.symm.trans stages.h12)
  subst state12
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_13 rest bounds cap.vto_copy cap.vmax_1_value cap.vsub_3 stages.s12,?_⟩
  intro state13 executed13
  have matched13 : state13=stages.s13 := Option.some.inj (executed13.symm.trans stages.h13)
  subst state13
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_14 rest bounds cap.vsub_3 cap.vexp_1 stages.s13,?_⟩
  intro state14 executed14
  have matched14 : state14=stages.s14 := Option.some.inj (executed14.symm.trans stages.h14)
  subst state14
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_15 rest bounds cap.vneg_2 cap.vsum_1 cap.vdiv stages.s14,?_⟩
  intro state15 executed15
  have matched15 : state15=stages.s15 := Option.some.inj (executed15.symm.trans stages.h15)
  subst state15
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_16 rest bounds cap.vdiv cap.vexp_1 cap.vmul stages.s15,?_⟩
  intro state16 executed16
  have matched16 : state16=stages.s16 := Option.some.inj (executed16.symm.trans stages.h16)
  subst state16
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_17 rest bounds cap.vmul cap.vneg_3 stages.s16,?_⟩
  intro state17 executed17
  have matched17 : state17=stages.s17 := Option.some.inj (executed17.symm.trans stages.h17)
  subst state17
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_18 rest bounds cap.vneg_3 cap.vsum_2 stages.s17,?_⟩
  intro state18 executed18
  have matched18 : state18=stages.s18 := Option.some.inj (executed18.symm.trans stages.h18)
  subst state18
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_19 rest bounds cap.vneg_2 cap.vsum_2 cap.vadd stages.s18,?_⟩
  intro state19 executed19
  have matched19 : state19=stages.s19 := Option.some.inj (executed19.symm.trans stages.h19)
  subst state19
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_20 rest bounds cap.vneg_3 cap.vneg_4 stages.s19,?_⟩
  intro state20 executed20
  have matched20 : state20=stages.s20 := Option.some.inj (executed20.symm.trans stages.h20)
  subst state20
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_21 rest bounds cap.vneg_1 cap.vscatter_add stages.s20,?_⟩
  intro state21 executed21
  have matched21 : state21=stages.s21 := Option.some.inj (executed21.symm.trans stages.h21)
  subst state21
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_22 rest bounds cap.vneg_4 cap.vwhere_1 cap.vgather_1 stages.s21 bound_22,?_⟩
  intro state22 executed22
  have matched22 : state22=stages.s22 := Option.some.inj (executed22.symm.trans stages.h22)
  subst state22
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_23 rest bounds cap.vscatter_add cap.vgather_1 cap.vadd_1 stages.s22,?_⟩
  intro state23 executed23
  have matched23 : state23=stages.s23 := Option.some.inj (executed23.symm.trans stages.h23)
  subst state23
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_24 rest bounds cap.vneg_4 cap.vadd_2 stages.s23,?_⟩
  intro state24 executed24
  have matched24 : state24=stages.s24 := Option.some.inj (executed24.symm.trans stages.h24)
  subst state24
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_25 rest bounds cap.vadd_2 cap.vwhere_1 cap.vadd_1 cap.vscatter stages.s24,?_⟩
  intro state25 executed25
  have matched25 : state25=stages.s25 := Option.some.inj (executed25.symm.trans stages.h25)
  subst state25
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_26 rest bounds cap.vscatter cap.vmax_1_index cap.vgather_2 stages.s25 bound_26,?_⟩
  intro state26 executed26
  have matched26 : state26=stages.s26 := Option.some.inj (executed26.symm.trans stages.h26)
  subst state26
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_27 rest bounds cap.vgather_2 cap.vadd cap.vadd_3 stages.s26,?_⟩
  intro state27 executed27
  have matched27 : state27=stages.s27 := Option.some.inj (executed27.symm.trans stages.h27)
  subst state27
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_28 rest bounds cap.vscatter cap.vadd_4 stages.s27,?_⟩
  intro state28 executed28
  have matched28 : state28=stages.s28 := Option.some.inj (executed28.symm.trans stages.h28)
  subst state28
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_29 rest bounds cap.vadd_4 cap.vmax_1_index cap.vadd_3 cap.vscatter_1 stages.s28,?_⟩
  intro state29 executed29
  have matched29 : state29=stages.s29 := Option.some.inj (executed29.symm.trans stages.h29)
  subst state29
  rw [Safety.traceSafeList_append]
  refine ⟨safe_original_30 rest bounds cap.vscatter_1 cap.vto_copy_2 stages.s29,?_⟩
  intro state30 executed30
  have matched30 : state30=stages.s30 := Option.some.inj (executed30.symm.trans stages.h30)
  subst state30
  exact safe_original_31 rest bounds cap.vto_copy_2 cap.out stages.s30

theorem candidate_safe (rest : Algebra Carrier) (bounds : RegionName → Nat) (cap : Capacity bounds)
    (seed : State Carrier) (stages : CandidateTrace rest seed) :
    Safety.traceSafeList (model rest) bounds
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_dx.Kernels.candidate.surfaceBody seed := by
  rw [candidate_stages]
  simp only [List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_0 rest bounds cap.parameter1 cap.candidate_vge seed,?_⟩
  intro state0 executed0
  have matched0 : state0=stages.s0 := Option.some.inj (executed0.symm.trans stages.h0)
  subst state0
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_1 rest bounds cap.candidate_vge cap.parameter0 cap.candidate_vwhere stages.s0,?_⟩
  intro state1 executed1
  have matched1 : state1=stages.s1 := Option.some.inj (executed1.symm.trans stages.h1)
  subst state1
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_2 rest bounds cap.input0 cap.candidate_vto_copy stages.s1,?_⟩
  intro state2 executed2
  have matched2 : state2=stages.s2 := Option.some.inj (executed2.symm.trans stages.h2)
  subst state2
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_3 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_value stages.s2,?_⟩
  intro state3 executed3
  have matched3 : state3=stages.s3 := Option.some.inj (executed3.symm.trans stages.h3)
  subst state3
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_4 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_index stages.s3,?_⟩
  intro state4 executed4
  have matched4 : state4=stages.s4 := Option.some.inj (executed4.symm.trans stages.h4)
  subst state4
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_5 rest bounds cap.candidate_vto_copy cap.candidate_vmax_1_value cap.candidate_vsub stages.s4,?_⟩
  intro state5 executed5
  have matched5 : state5=stages.s5 := Option.some.inj (executed5.symm.trans stages.h5)
  subst state5
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_6 rest bounds cap.candidate_vsub cap.candidate_vexp stages.s5,?_⟩
  intro state6 executed6
  have matched6 : state6=stages.s6 := Option.some.inj (executed6.symm.trans stages.h6)
  subst state6
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_7 rest bounds cap.candidate_vexp cap.candidate_vsum_1 stages.s6,?_⟩
  intro state7 executed7
  have matched7 : state7=stages.s7 := Option.some.inj (executed7.symm.trans stages.h7)
  subst state7
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_8 rest bounds cap.input1 cap.candidate_vto_copy_1 stages.s7,?_⟩
  intro state8 executed8
  have matched8 : state8=stages.s8 := Option.some.inj (executed8.symm.trans stages.h8)
  subst state8
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_9 rest bounds cap.input0 cap.candidate_vto_copy_2 stages.s8,?_⟩
  intro state9 executed9
  have matched9 : state9=stages.s9 := Option.some.inj (executed9.symm.trans stages.h9)
  subst state9
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_10 rest bounds cap.candidate_vto_copy_2 cap.candidate_vmax_1_value cap.candidate_vsub_3 stages.s9,?_⟩
  intro state10 executed10
  have matched10 : state10=stages.s10 := Option.some.inj (executed10.symm.trans stages.h10)
  subst state10
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_11 rest bounds cap.candidate_vsub_3 cap.candidate_vexp_1 stages.s10,?_⟩
  intro state11 executed11
  have matched11 : state11=stages.s11 := Option.some.inj (executed11.symm.trans stages.h11)
  subst state11
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_12 rest bounds cap.candidate_vexp_1 cap.candidate_vsum_1 cap.candidate_vdiv stages.s11,?_⟩
  intro state12 executed12
  have matched12 : state12=stages.s12 := Option.some.inj (executed12.symm.trans stages.h12)
  subst state12
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_13 rest bounds cap.candidate_vwhere cap.candidate_veq stages.s12,?_⟩
  intro state13 executed13
  have matched13 : state13=stages.s13 := Option.some.inj (executed13.symm.trans stages.h13)
  subst state13
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_14 rest bounds cap.candidate_vdiv cap.candidate_vsub_4 stages.s13,?_⟩
  intro state14 executed14
  have matched14 : state14=stages.s14 := Option.some.inj (executed14.symm.trans stages.h14)
  subst state14
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_15 rest bounds cap.candidate_veq cap.candidate_vsub_4 cap.candidate_vdiv cap.candidate_vwhere_3 stages.s14,?_⟩
  intro state15 executed15
  have matched15 : state15=stages.s15 := Option.some.inj (executed15.symm.trans stages.h15)
  subst state15
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_16 rest bounds cap.candidate_vwhere cap.candidate_vne_1 stages.s15,?_⟩
  intro state16 executed16
  have matched16 : state16=stages.s16 := Option.some.inj (executed16.symm.trans stages.h16)
  subst state16
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_17 rest bounds cap.candidate_vwhere_3 cap.candidate_vto_copy_1 cap.candidate_vmul stages.s16,?_⟩
  intro state17 executed17
  have matched17 : state17=stages.s17 := Option.some.inj (executed17.symm.trans stages.h17)
  subst state17
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_18 rest bounds cap.candidate_vne_1 cap.candidate_vmul cap.candidate_vwhere_4 stages.s17,?_⟩
  intro state18 executed18
  have matched18 : state18=stages.s18 := Option.some.inj (executed18.symm.trans stages.h18)
  subst state18
  rw [Safety.traceSafeList_append]
  refine ⟨safe_candidate_19 rest bounds cap.candidate_vwhere_4 cap.candidate_vto_copy_3 stages.s18,?_⟩
  intro state19 executed19
  have matched19 : state19=stages.s19 := Option.some.inj (executed19.symm.trans stages.h19)
  subst state19
  exact safe_candidate_20 rest bounds cap.candidate_vto_copy_3 cap.out stages.s19

#axiomsClean original_safe
#axiomsClean candidate_safe
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
