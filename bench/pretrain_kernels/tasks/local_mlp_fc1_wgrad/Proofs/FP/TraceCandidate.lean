import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Safety10
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Safety11
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Safety12
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Safety13
import bench.pretrain_kernels.tasks.local_mlp_fc1_wgrad.Proofs.FP.Safety14

namespace VeriTile.Triton.FP.MLPBackwardFC1
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6500

theorem frameRunCandidate0 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate0 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmul" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate0 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate0 rest 12582912 s).property)
  rw [result]
  exact frameCandidate0 rest 12582912 s q k outside

theorem frameRunCandidate1 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate1 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmul_1" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate1 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate1 rest 12582912 s).property)
  rw [result]
  exact frameCandidate1 rest 12582912 s q k outside

theorem frameRunCandidate2 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate2 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmul_2" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate2 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate2 rest 12582912 s).property)
  rw [result]
  exact frameCandidate2 rest 12582912 s q k outside

theorem frameRunCandidate3 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate3 25165824).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vcat" ∨ 25165824≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate3 rest 25165824 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate3 rest 25165824 s).property)
  rw [result]
  exact frameCandidate3 rest 25165824 s q k outside

theorem frameRunCandidate4 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate4 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmm" ∨ 256*12288≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate4 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate4 rest 256 s).property)
  rw [result]
  exact frameCandidate4 rest 256 s q k outside

theorem frameRunCandidate5 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate5 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vto_copy" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate5 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate5 rest 1572864 s).property)
  rw [result]
  exact frameCandidate5 rest 1572864 s q k outside

theorem frameRunCandidate6 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate6 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vsilu" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate6 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate6 rest 1572864 s).property)
  rw [result]
  exact frameCandidate6 rest 1572864 s q k outside

theorem frameRunCandidate7 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate7 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vto_copy_1" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate7 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate7 rest 1572864 s).property)
  rw [result]
  exact frameCandidate7 rest 1572864 s q k outside

theorem frameRunCandidate8 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate8 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmm_2" ∨ 256*6144≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate8 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate8 rest 256 s).property)
  rw [result]
  exact frameCandidate8 rest 256 s q k outside

theorem frameRunCandidate9 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate9 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vto_copy_3" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate9 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate9 rest 1572864 s).property)
  rw [result]
  exact frameCandidate9 rest 1572864 s q k outside

theorem frameRunCandidate10 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate10 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmul_4" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate10 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate10 rest 1572864 s).property)
  rw [result]
  exact frameCandidate10 rest 1572864 s q k outside

theorem frameRunCandidate11 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate11 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmul_5" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate11 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate11 rest 1572864 s).property)
  rw [result]
  exact frameCandidate11 rest 1572864 s q k outside

theorem frameRunCandidate12 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate12 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vto_copy_4" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate12 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate12 rest 1572864 s).property)
  rw [result]
  exact frameCandidate12 rest 1572864 s q k outside

theorem frameRunCandidate13 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate13 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vsilu_backward" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate13 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate13 rest 1572864 s).property)
  rw [result]
  exact frameCandidate13 rest 1572864 s q k outside

theorem frameRunCandidate14 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate14 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vto_copy_5" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate14 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate14 rest 1572864 s).property)
  rw [result]
  exact frameCandidate14 rest 1572864 s q k outside

theorem frameRunCandidate15 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate15 3145728).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vcat_1" ∨ 3145728≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate15 rest 3145728 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate15 rest 3145728 s).property)
  rw [result]
  exact frameCandidate15 rest 3145728 s q k outside

theorem frameRunCandidate16 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate16 12288).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"candidate_vmm_3" ∨ 12288*2048≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate16 rest 12288 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate16 rest 12288 s).property)
  rw [result]
  exact frameCandidate16 rest 12288 s q k outside

theorem frameRunCandidate17 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageCandidate17 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"out" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execCandidate17 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execCandidate17 rest 12582912 s).property)
  rw [result]
  exact frameCandidate17 rest 12582912 s q k outside

structure TraceCandidate (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  s6 : State Carrier
  s7 : State Carrier
  s8 : State Carrier
  s9 : State Carrier
  s10 : State Carrier
  s11 : State Carrier
  s12 : State Carrier
  s13 : State Carrier
  s14 : State Carrier
  s15 : State Carrier
  s16 : State Carrier
  s17 : State Carrier
  r0 : run (profile rest) (stageCandidate0 12582912).surfaceBody initial=some s0
  r1 : run (profile rest) (stageCandidate1 12582912).surfaceBody s0=some s1
  r2 : run (profile rest) (stageCandidate2 12582912).surfaceBody s1=some s2
  r3 : run (profile rest) (stageCandidate3 25165824).surfaceBody s2=some s3
  r4 : run (profile rest) (stageCandidate4 256).surfaceBody s3=some s4
  r5 : run (profile rest) (stageCandidate5 1572864).surfaceBody s4=some s5
  r6 : run (profile rest) (stageCandidate6 1572864).surfaceBody s5=some s6
  r7 : run (profile rest) (stageCandidate7 1572864).surfaceBody s6=some s7
  r8 : run (profile rest) (stageCandidate8 256).surfaceBody s7=some s8
  r9 : run (profile rest) (stageCandidate9 1572864).surfaceBody s8=some s9
  r10 : run (profile rest) (stageCandidate10 1572864).surfaceBody s9=some s10
  r11 : run (profile rest) (stageCandidate11 1572864).surfaceBody s10=some s11
  r12 : run (profile rest) (stageCandidate12 1572864).surfaceBody s11=some s12
  r13 : run (profile rest) (stageCandidate13 1572864).surfaceBody s12=some s13
  r14 : run (profile rest) (stageCandidate14 1572864).surfaceBody s13=some s14
  r15 : run (profile rest) (stageCandidate15 3145728).surfaceBody s14=some s15
  r16 : run (profile rest) (stageCandidate16 12288).surfaceBody s15=some s16
  r17 : run (profile rest) (stageCandidate17 12582912).surfaceBody s16=some s17

def traceCandidate (rest : Algebra Carrier) (initial : State Carrier) : TraceCandidate rest initial := by
  obtain ⟨s0,r0⟩ := execCandidate0 rest 12582912 initial
  obtain ⟨s1,r1⟩ := execCandidate1 rest 12582912 s0
  obtain ⟨s2,r2⟩ := execCandidate2 rest 12582912 s1
  obtain ⟨s3,r3⟩ := execCandidate3 rest 25165824 s2
  obtain ⟨s4,r4⟩ := execCandidate4 rest 256 s3
  obtain ⟨s5,r5⟩ := execCandidate5 rest 1572864 s4
  obtain ⟨s6,r6⟩ := execCandidate6 rest 1572864 s5
  obtain ⟨s7,r7⟩ := execCandidate7 rest 1572864 s6
  obtain ⟨s8,r8⟩ := execCandidate8 rest 256 s7
  obtain ⟨s9,r9⟩ := execCandidate9 rest 1572864 s8
  obtain ⟨s10,r10⟩ := execCandidate10 rest 1572864 s9
  obtain ⟨s11,r11⟩ := execCandidate11 rest 1572864 s10
  obtain ⟨s12,r12⟩ := execCandidate12 rest 1572864 s11
  obtain ⟨s13,r13⟩ := execCandidate13 rest 1572864 s12
  obtain ⟨s14,r14⟩ := execCandidate14 rest 1572864 s13
  obtain ⟨s15,r15⟩ := execCandidate15 rest 3145728 s14
  obtain ⟨s16,r16⟩ := execCandidate16 rest 12288 s15
  obtain ⟨s17,r17⟩ := execCandidate17 rest 12582912 s16
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩

theorem runCandidate (rest : Algebra Carrier) (initial : State Carrier) (t : TraceCandidate rest initial) :
    run (profile rest) (source Bool.true).surfaceBody initial=some t.s17 := by
  simp only [candidate_code,List.append_assoc]
  rw [run_append,t.r0]
  simp only [Option.bind_some]
  rw [run_append,t.r1]
  simp only [Option.bind_some]
  rw [run_append,t.r2]
  simp only [Option.bind_some]
  rw [run_append,t.r3]
  simp only [Option.bind_some]
  rw [run_append,t.r4]
  simp only [Option.bind_some]
  rw [run_append,t.r5]
  simp only [Option.bind_some]
  rw [run_append,t.r6]
  simp only [Option.bind_some]
  rw [run_append,t.r7]
  simp only [Option.bind_some]
  rw [run_append,t.r8]
  simp only [Option.bind_some]
  rw [run_append,t.r9]
  simp only [Option.bind_some]
  rw [run_append,t.r10]
  simp only [Option.bind_some]
  rw [run_append,t.r11]
  simp only [Option.bind_some]
  rw [run_append,t.r12]
  simp only [Option.bind_some]
  rw [run_append,t.r13]
  simp only [Option.bind_some]
  rw [run_append,t.r14]
  simp only [Option.bind_some]
  rw [run_append,t.r15]
  simp only [Option.bind_some]
  rw [run_append,t.r16]
  simp only [Option.bind_some]
  exact t.r17

theorem traceSafeCandidate (rest : Algebra Carrier) (initial : State Carrier) (t : TraceCandidate rest initial)
    (bounds : RegionName → Nat)
    (h_parameter0 : 12582912≤bounds "parameter0")
    (h_candidate_vmul : 12582912≤bounds "candidate_vmul")
    (h_parameter1 : 12582912≤bounds "parameter1")
    (h_candidate_vmul_1 : 12582912≤bounds "candidate_vmul_1")
    (h_parameter2 : 12582912≤bounds "parameter2")
    (h_candidate_vmul_2 : 12582912≤bounds "candidate_vmul_2")
    (h_candidate_vcat : 25165824≤bounds "candidate_vcat")
    (h_input0 : 524288≤bounds "input0")
    (h_candidate_vmm : 3145728≤bounds "candidate_vmm")
    (h_candidate_vto_copy : 1572864≤bounds "candidate_vto_copy")
    (h_candidate_vsilu : 1572864≤bounds "candidate_vsilu")
    (h_candidate_vto_copy_1 : 1572864≤bounds "candidate_vto_copy_1")
    (h_input1 : 524288≤bounds "input1")
    (h_candidate_vmm_2 : 1572864≤bounds "candidate_vmm_2")
    (h_candidate_vto_copy_3 : 1572864≤bounds "candidate_vto_copy_3")
    (h_candidate_vmul_4 : 1572864≤bounds "candidate_vmul_4")
    (h_candidate_vmul_5 : 1572864≤bounds "candidate_vmul_5")
    (h_candidate_vto_copy_4 : 1572864≤bounds "candidate_vto_copy_4")
    (h_candidate_vsilu_backward : 1572864≤bounds "candidate_vsilu_backward")
    (h_candidate_vto_copy_5 : 1572864≤bounds "candidate_vto_copy_5")
    (h_candidate_vcat_1 : 3145728≤bounds "candidate_vcat_1")
    (h_candidate_vmm_3 : 25165824≤bounds "candidate_vmm_3")
    (h_out : 12582912≤bounds "out")
    : Safety.traceSafeList (profile rest) bounds (source Bool.true).surfaceBody initial := by
  simp only [candidate_code,List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate0 rest 12582912 (by decide) bounds h_parameter0 h_candidate_vmul initial,?_⟩
  intro s0 next0
  have e0 : s0=t.s0 := Option.some.inj (next0.symm.trans t.r0)
  subst s0
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate1 rest 12582912 (by decide) bounds h_parameter1 h_candidate_vmul_1 t.s0,?_⟩
  intro s1 next1
  have e1 : s1=t.s1 := Option.some.inj (next1.symm.trans t.r1)
  subst s1
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate2 rest 12582912 (by decide) bounds h_parameter2 h_candidate_vmul_2 t.s1,?_⟩
  intro s2 next2
  have e2 : s2=t.s2 := Option.some.inj (next2.symm.trans t.r2)
  subst s2
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate3 rest 25165824 (by decide) bounds h_candidate_vmul h_candidate_vmul_1 h_candidate_vcat t.s2,?_⟩
  intro s3 next3
  have e3 : s3=t.s3 := Option.some.inj (next3.symm.trans t.r3)
  subst s3
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate4 rest 256 (by decide) bounds h_input0 h_candidate_vcat h_candidate_vmm t.s3,?_⟩
  intro s4 next4
  have e4 : s4=t.s4 := Option.some.inj (next4.symm.trans t.r4)
  subst s4
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate5 rest 1572864 (by decide) bounds h_candidate_vmm h_candidate_vto_copy t.s4,?_⟩
  intro s5 next5
  have e5 : s5=t.s5 := Option.some.inj (next5.symm.trans t.r5)
  subst s5
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate6 rest 1572864 (by decide) bounds h_candidate_vto_copy h_candidate_vsilu t.s5,?_⟩
  intro s6 next6
  have e6 : s6=t.s6 := Option.some.inj (next6.symm.trans t.r6)
  subst s6
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate7 rest 1572864 (by decide) bounds h_candidate_vmm h_candidate_vto_copy_1 t.s6,?_⟩
  intro s7 next7
  have e7 : s7=t.s7 := Option.some.inj (next7.symm.trans t.r7)
  subst s7
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate8 rest 256 (by decide) bounds h_input1 h_candidate_vmul_2 h_candidate_vmm_2 t.s7,?_⟩
  intro s8 next8
  have e8 : s8=t.s8 := Option.some.inj (next8.symm.trans t.r8)
  subst s8
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate9 rest 1572864 (by decide) bounds h_candidate_vmm_2 h_candidate_vto_copy_3 t.s8,?_⟩
  intro s9 next9
  have e9 : s9=t.s9 := Option.some.inj (next9.symm.trans t.r9)
  subst s9
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate10 rest 1572864 (by decide) bounds h_candidate_vto_copy_3 h_candidate_vsilu h_candidate_vmul_4 t.s9,?_⟩
  intro s10 next10
  have e10 : s10=t.s10 := Option.some.inj (next10.symm.trans t.r10)
  subst s10
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate11 rest 1572864 (by decide) bounds h_candidate_vto_copy_3 h_candidate_vto_copy_1 h_candidate_vmul_5 t.s10,?_⟩
  intro s11 next11
  have e11 : s11=t.s11 := Option.some.inj (next11.symm.trans t.r11)
  subst s11
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate12 rest 1572864 (by decide) bounds h_candidate_vmul_4 h_candidate_vto_copy_4 t.s11,?_⟩
  intro s12 next12
  have e12 : s12=t.s12 := Option.some.inj (next12.symm.trans t.r12)
  subst s12
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate13 rest 1572864 (by decide) bounds h_candidate_vmul_5 h_candidate_vto_copy h_candidate_vsilu_backward t.s12,?_⟩
  intro s13 next13
  have e13 : s13=t.s13 := Option.some.inj (next13.symm.trans t.r13)
  subst s13
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate14 rest 1572864 (by decide) bounds h_candidate_vsilu_backward h_candidate_vto_copy_5 t.s13,?_⟩
  intro s14 next14
  have e14 : s14=t.s14 := Option.some.inj (next14.symm.trans t.r14)
  subst s14
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate15 rest 3145728 (by decide) bounds h_candidate_vto_copy_5 h_candidate_vto_copy_4 h_candidate_vcat_1 t.s14,?_⟩
  intro s15 next15
  have e15 : s15=t.s15 := Option.some.inj (next15.symm.trans t.r15)
  subst s15
  rw [Safety.traceSafeList_append]
  refine ⟨safeCandidate16 rest 12288 (by decide) bounds h_candidate_vcat_1 h_input0 h_candidate_vmm_3 t.s15,?_⟩
  intro s16 next16
  have e16 : s16=t.s16 := Option.some.inj (next16.symm.trans t.r16)
  subst s16
  exact safeCandidate17 rest 12582912 (by decide) bounds h_candidate_vmm_3 h_out t.s16

theorem traceFrameCandidate (rest : Algebra Carrier) (initial : State Carrier) (t : TraceCandidate rest initial)
    (q : RegionName) (k : Nat)
    (o0 : q≠"candidate_vmul" ∨ 12582912≤k)
    (o1 : q≠"candidate_vmul_1" ∨ 12582912≤k)
    (o2 : q≠"candidate_vmul_2" ∨ 12582912≤k)
    (o3 : q≠"candidate_vcat" ∨ 25165824≤k)
    (o4 : q≠"candidate_vmm" ∨ 3145728≤k)
    (o5 : q≠"candidate_vto_copy" ∨ 1572864≤k)
    (o6 : q≠"candidate_vsilu" ∨ 1572864≤k)
    (o7 : q≠"candidate_vto_copy_1" ∨ 1572864≤k)
    (o8 : q≠"candidate_vmm_2" ∨ 1572864≤k)
    (o9 : q≠"candidate_vto_copy_3" ∨ 1572864≤k)
    (o10 : q≠"candidate_vmul_4" ∨ 1572864≤k)
    (o11 : q≠"candidate_vmul_5" ∨ 1572864≤k)
    (o12 : q≠"candidate_vto_copy_4" ∨ 1572864≤k)
    (o13 : q≠"candidate_vsilu_backward" ∨ 1572864≤k)
    (o14 : q≠"candidate_vto_copy_5" ∨ 1572864≤k)
    (o15 : q≠"candidate_vcat_1" ∨ 3145728≤k)
    (o16 : q≠"candidate_vmm_3" ∨ 25165824≤k)
    (o17 : q≠"out" ∨ 12582912≤k)
    : t.s17.mem q k=initial.mem q k := by
  rw [frameRunCandidate17 rest t.s16 t.s17 t.r17 q k o17,
    frameRunCandidate16 rest t.s15 t.s16 t.r16 q k o16,
    frameRunCandidate15 rest t.s14 t.s15 t.r15 q k o15,
    frameRunCandidate14 rest t.s13 t.s14 t.r14 q k o14,
    frameRunCandidate13 rest t.s12 t.s13 t.r13 q k o13,
    frameRunCandidate12 rest t.s11 t.s12 t.r12 q k o12,
    frameRunCandidate11 rest t.s10 t.s11 t.r11 q k o11,
    frameRunCandidate10 rest t.s9 t.s10 t.r10 q k o10,
    frameRunCandidate9 rest t.s8 t.s9 t.r9 q k o9,
    frameRunCandidate8 rest t.s7 t.s8 t.r8 q k o8,
    frameRunCandidate7 rest t.s6 t.s7 t.r7 q k o7,
    frameRunCandidate6 rest t.s5 t.s6 t.r6 q k o6,
    frameRunCandidate5 rest t.s4 t.s5 t.r5 q k o5,
    frameRunCandidate4 rest t.s3 t.s4 t.r4 q k o4,
    frameRunCandidate3 rest t.s2 t.s3 t.r3 q k o3,
    frameRunCandidate2 rest t.s1 t.s2 t.r2 q k o2,
    frameRunCandidate1 rest t.s0 t.s1 t.r1 q k o1,
    frameRunCandidate0 rest initial t.s0 t.r0 q k o0]

#axiomsClean runCandidate
#axiomsClean traceSafeCandidate
#axiomsClean traceFrameCandidate
end
end VeriTile.Triton.FP.MLPBackwardFC1
