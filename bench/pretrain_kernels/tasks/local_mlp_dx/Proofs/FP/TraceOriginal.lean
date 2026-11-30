import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Safety00
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Safety01
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Safety02
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Safety03
import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Safety04

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 6500

theorem frameRunOriginal0 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal0 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmul" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal0 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal0 rest 12582912 s).property)
  rw [result]
  exact frameOriginal0 rest 12582912 s q k outside

theorem frameRunOriginal1 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal1 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmul_1" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal1 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal1 rest 12582912 s).property)
  rw [result]
  exact frameOriginal1 rest 12582912 s q k outside

theorem frameRunOriginal2 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal2 12582912).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmul_2" ∨ 12582912≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal2 rest 12582912 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal2 rest 12582912 s).property)
  rw [result]
  exact frameOriginal2 rest 12582912 s q k outside

theorem frameRunOriginal3 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal3 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmm" ∨ 256*6144≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal3 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal3 rest 256 s).property)
  rw [result]
  exact frameOriginal3 rest 256 s q k outside

theorem frameRunOriginal4 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal4 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmm_1" ∨ 256*6144≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal4 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal4 rest 256 s).property)
  rw [result]
  exact frameOriginal4 rest 256 s q k outside

theorem frameRunOriginal5 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal5 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vto_copy" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal5 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal5 rest 1572864 s).property)
  rw [result]
  exact frameOriginal5 rest 1572864 s q k outside

theorem frameRunOriginal6 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal6 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vsilu" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal6 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal6 rest 1572864 s).property)
  rw [result]
  exact frameOriginal6 rest 1572864 s q k outside

theorem frameRunOriginal7 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal7 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vto_copy_1" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal7 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal7 rest 1572864 s).property)
  rw [result]
  exact frameOriginal7 rest 1572864 s q k outside

theorem frameRunOriginal8 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal8 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmm_3" ∨ 256*6144≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal8 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal8 rest 256 s).property)
  rw [result]
  exact frameOriginal8 rest 256 s q k outside

theorem frameRunOriginal9 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal9 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vto_copy_3" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal9 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal9 rest 1572864 s).property)
  rw [result]
  exact frameOriginal9 rest 1572864 s q k outside

theorem frameRunOriginal10 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal10 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmul_4" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal10 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal10 rest 1572864 s).property)
  rw [result]
  exact frameOriginal10 rest 1572864 s q k outside

theorem frameRunOriginal11 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal11 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmul_5" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal11 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal11 rest 1572864 s).property)
  rw [result]
  exact frameOriginal11 rest 1572864 s q k outside

theorem frameRunOriginal12 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal12 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vto_copy_4" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal12 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal12 rest 1572864 s).property)
  rw [result]
  exact frameOriginal12 rest 1572864 s q k outside

theorem frameRunOriginal13 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal13 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vsilu_backward" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal13 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal13 rest 1572864 s).property)
  rw [result]
  exact frameOriginal13 rest 1572864 s q k outside

theorem frameRunOriginal14 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal14 1572864).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vto_copy_5" ∨ 1572864≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal14 rest 1572864 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal14 rest 1572864 s).property)
  rw [result]
  exact frameOriginal14 rest 1572864 s q k outside

theorem frameRunOriginal15 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal15 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmm_4" ∨ 256*2048≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal15 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal15 rest 256 s).property)
  rw [result]
  exact frameOriginal15 rest 256 s q k outside

theorem frameRunOriginal16 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal16 256).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vmm_5" ∨ 256*2048≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal16 rest 256 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal16 rest 256 s).property)
  rw [result]
  exact frameOriginal16 rest 256 s q k outside

theorem frameRunOriginal17 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal17 524288).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"vadd" ∨ 524288≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal17 rest 524288 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal17 rest 524288 s).property)
  rw [result]
  exact frameOriginal17 rest 524288 s q k outside

theorem frameRunOriginal18 (rest : Algebra Carrier) (s t : State Carrier)
    (executed : run (profile rest) (stageOriginal18 524288).surfaceBody s=some t)
    (q : RegionName) (k : Nat) (outside : q≠"out" ∨ 524288≤k) :
    t.mem q k=s.mem q k := by
  have result : t=(execOriginal18 rest 524288 s).val :=
    Option.some.inj (executed.symm.trans (execOriginal18 rest 524288 s).property)
  rw [result]
  exact frameOriginal18 rest 524288 s q k outside

structure TraceOriginal (rest : Algebra Carrier) (initial : State Carrier) where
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
  s18 : State Carrier
  r0 : run (profile rest) (stageOriginal0 12582912).surfaceBody initial=some s0
  r1 : run (profile rest) (stageOriginal1 12582912).surfaceBody s0=some s1
  r2 : run (profile rest) (stageOriginal2 12582912).surfaceBody s1=some s2
  r3 : run (profile rest) (stageOriginal3 256).surfaceBody s2=some s3
  r4 : run (profile rest) (stageOriginal4 256).surfaceBody s3=some s4
  r5 : run (profile rest) (stageOriginal5 1572864).surfaceBody s4=some s5
  r6 : run (profile rest) (stageOriginal6 1572864).surfaceBody s5=some s6
  r7 : run (profile rest) (stageOriginal7 1572864).surfaceBody s6=some s7
  r8 : run (profile rest) (stageOriginal8 256).surfaceBody s7=some s8
  r9 : run (profile rest) (stageOriginal9 1572864).surfaceBody s8=some s9
  r10 : run (profile rest) (stageOriginal10 1572864).surfaceBody s9=some s10
  r11 : run (profile rest) (stageOriginal11 1572864).surfaceBody s10=some s11
  r12 : run (profile rest) (stageOriginal12 1572864).surfaceBody s11=some s12
  r13 : run (profile rest) (stageOriginal13 1572864).surfaceBody s12=some s13
  r14 : run (profile rest) (stageOriginal14 1572864).surfaceBody s13=some s14
  r15 : run (profile rest) (stageOriginal15 256).surfaceBody s14=some s15
  r16 : run (profile rest) (stageOriginal16 256).surfaceBody s15=some s16
  r17 : run (profile rest) (stageOriginal17 524288).surfaceBody s16=some s17
  r18 : run (profile rest) (stageOriginal18 524288).surfaceBody s17=some s18

def traceOriginal (rest : Algebra Carrier) (initial : State Carrier) : TraceOriginal rest initial := by
  obtain ⟨s0,r0⟩ := execOriginal0 rest 12582912 initial
  obtain ⟨s1,r1⟩ := execOriginal1 rest 12582912 s0
  obtain ⟨s2,r2⟩ := execOriginal2 rest 12582912 s1
  obtain ⟨s3,r3⟩ := execOriginal3 rest 256 s2
  obtain ⟨s4,r4⟩ := execOriginal4 rest 256 s3
  obtain ⟨s5,r5⟩ := execOriginal5 rest 1572864 s4
  obtain ⟨s6,r6⟩ := execOriginal6 rest 1572864 s5
  obtain ⟨s7,r7⟩ := execOriginal7 rest 1572864 s6
  obtain ⟨s8,r8⟩ := execOriginal8 rest 256 s7
  obtain ⟨s9,r9⟩ := execOriginal9 rest 1572864 s8
  obtain ⟨s10,r10⟩ := execOriginal10 rest 1572864 s9
  obtain ⟨s11,r11⟩ := execOriginal11 rest 1572864 s10
  obtain ⟨s12,r12⟩ := execOriginal12 rest 1572864 s11
  obtain ⟨s13,r13⟩ := execOriginal13 rest 1572864 s12
  obtain ⟨s14,r14⟩ := execOriginal14 rest 1572864 s13
  obtain ⟨s15,r15⟩ := execOriginal15 rest 256 s14
  obtain ⟨s16,r16⟩ := execOriginal16 rest 256 s15
  obtain ⟨s17,r17⟩ := execOriginal17 rest 524288 s16
  obtain ⟨s18,r18⟩ := execOriginal18 rest 524288 s17
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩

theorem runOriginal (rest : Algebra Carrier) (initial : State Carrier) (t : TraceOriginal rest initial) :
    run (profile rest) (source Bool.false).surfaceBody initial=some t.s18 := by
  simp only [original_code,List.append_assoc]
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
  rw [run_append,t.r17]
  simp only [Option.bind_some]
  exact t.r18

theorem traceSafeOriginal (rest : Algebra Carrier) (initial : State Carrier) (t : TraceOriginal rest initial)
    (bounds : RegionName → Nat)
    (h_parameter0 : 12582912≤bounds "parameter0")
    (h_vmul : 12582912≤bounds "vmul")
    (h_parameter1 : 12582912≤bounds "parameter1")
    (h_vmul_1 : 12582912≤bounds "vmul_1")
    (h_parameter2 : 12582912≤bounds "parameter2")
    (h_vmul_2 : 12582912≤bounds "vmul_2")
    (h_input0 : 524288≤bounds "input0")
    (h_vmm : 1572864≤bounds "vmm")
    (h_vmm_1 : 1572864≤bounds "vmm_1")
    (h_vto_copy : 1572864≤bounds "vto_copy")
    (h_vsilu : 1572864≤bounds "vsilu")
    (h_vto_copy_1 : 1572864≤bounds "vto_copy_1")
    (h_input1 : 524288≤bounds "input1")
    (h_vmm_3 : 1572864≤bounds "vmm_3")
    (h_vto_copy_3 : 1572864≤bounds "vto_copy_3")
    (h_vmul_4 : 1572864≤bounds "vmul_4")
    (h_vmul_5 : 1572864≤bounds "vmul_5")
    (h_vto_copy_4 : 1572864≤bounds "vto_copy_4")
    (h_vsilu_backward : 1572864≤bounds "vsilu_backward")
    (h_vto_copy_5 : 1572864≤bounds "vto_copy_5")
    (h_vmm_4 : 524288≤bounds "vmm_4")
    (h_vmm_5 : 524288≤bounds "vmm_5")
    (h_vadd : 524288≤bounds "vadd")
    (h_out : 524288≤bounds "out")
    : Safety.traceSafeList (profile rest) bounds (source Bool.false).surfaceBody initial := by
  simp only [original_code,List.append_assoc]
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal0 rest 12582912 (by decide) bounds h_parameter0 h_vmul initial,?_⟩
  intro s0 next0
  have e0 : s0=t.s0 := Option.some.inj (next0.symm.trans t.r0)
  subst s0
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal1 rest 12582912 (by decide) bounds h_parameter1 h_vmul_1 t.s0,?_⟩
  intro s1 next1
  have e1 : s1=t.s1 := Option.some.inj (next1.symm.trans t.r1)
  subst s1
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal2 rest 12582912 (by decide) bounds h_parameter2 h_vmul_2 t.s1,?_⟩
  intro s2 next2
  have e2 : s2=t.s2 := Option.some.inj (next2.symm.trans t.r2)
  subst s2
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal3 rest 256 (by decide) bounds h_input0 h_vmul h_vmm t.s2,?_⟩
  intro s3 next3
  have e3 : s3=t.s3 := Option.some.inj (next3.symm.trans t.r3)
  subst s3
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal4 rest 256 (by decide) bounds h_input0 h_vmul_1 h_vmm_1 t.s3,?_⟩
  intro s4 next4
  have e4 : s4=t.s4 := Option.some.inj (next4.symm.trans t.r4)
  subst s4
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal5 rest 1572864 (by decide) bounds h_vmm h_vto_copy t.s4,?_⟩
  intro s5 next5
  have e5 : s5=t.s5 := Option.some.inj (next5.symm.trans t.r5)
  subst s5
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal6 rest 1572864 (by decide) bounds h_vto_copy h_vsilu t.s5,?_⟩
  intro s6 next6
  have e6 : s6=t.s6 := Option.some.inj (next6.symm.trans t.r6)
  subst s6
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal7 rest 1572864 (by decide) bounds h_vmm_1 h_vto_copy_1 t.s6,?_⟩
  intro s7 next7
  have e7 : s7=t.s7 := Option.some.inj (next7.symm.trans t.r7)
  subst s7
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal8 rest 256 (by decide) bounds h_input1 h_vmul_2 h_vmm_3 t.s7,?_⟩
  intro s8 next8
  have e8 : s8=t.s8 := Option.some.inj (next8.symm.trans t.r8)
  subst s8
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal9 rest 1572864 (by decide) bounds h_vmm_3 h_vto_copy_3 t.s8,?_⟩
  intro s9 next9
  have e9 : s9=t.s9 := Option.some.inj (next9.symm.trans t.r9)
  subst s9
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal10 rest 1572864 (by decide) bounds h_vto_copy_3 h_vsilu h_vmul_4 t.s9,?_⟩
  intro s10 next10
  have e10 : s10=t.s10 := Option.some.inj (next10.symm.trans t.r10)
  subst s10
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal11 rest 1572864 (by decide) bounds h_vto_copy_3 h_vto_copy_1 h_vmul_5 t.s10,?_⟩
  intro s11 next11
  have e11 : s11=t.s11 := Option.some.inj (next11.symm.trans t.r11)
  subst s11
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal12 rest 1572864 (by decide) bounds h_vmul_4 h_vto_copy_4 t.s11,?_⟩
  intro s12 next12
  have e12 : s12=t.s12 := Option.some.inj (next12.symm.trans t.r12)
  subst s12
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal13 rest 1572864 (by decide) bounds h_vmul_5 h_vto_copy h_vsilu_backward t.s12,?_⟩
  intro s13 next13
  have e13 : s13=t.s13 := Option.some.inj (next13.symm.trans t.r13)
  subst s13
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal14 rest 1572864 (by decide) bounds h_vsilu_backward h_vto_copy_5 t.s13,?_⟩
  intro s14 next14
  have e14 : s14=t.s14 := Option.some.inj (next14.symm.trans t.r14)
  subst s14
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal15 rest 256 (by decide) bounds h_vto_copy_4 h_vmul_1 h_vmm_4 t.s14,?_⟩
  intro s15 next15
  have e15 : s15=t.s15 := Option.some.inj (next15.symm.trans t.r15)
  subst s15
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal16 rest 256 (by decide) bounds h_vto_copy_5 h_vmul h_vmm_5 t.s15,?_⟩
  intro s16 next16
  have e16 : s16=t.s16 := Option.some.inj (next16.symm.trans t.r16)
  subst s16
  rw [Safety.traceSafeList_append]
  refine ⟨safeOriginal17 rest 524288 (by decide) bounds h_vmm_4 h_vmm_5 h_vadd t.s16,?_⟩
  intro s17 next17
  have e17 : s17=t.s17 := Option.some.inj (next17.symm.trans t.r17)
  subst s17
  exact safeOriginal18 rest 524288 (by decide) bounds h_vadd h_out t.s17

theorem traceFrameOriginal (rest : Algebra Carrier) (initial : State Carrier) (t : TraceOriginal rest initial)
    (q : RegionName) (k : Nat)
    (o0 : q≠"vmul" ∨ 12582912≤k)
    (o1 : q≠"vmul_1" ∨ 12582912≤k)
    (o2 : q≠"vmul_2" ∨ 12582912≤k)
    (o3 : q≠"vmm" ∨ 1572864≤k)
    (o4 : q≠"vmm_1" ∨ 1572864≤k)
    (o5 : q≠"vto_copy" ∨ 1572864≤k)
    (o6 : q≠"vsilu" ∨ 1572864≤k)
    (o7 : q≠"vto_copy_1" ∨ 1572864≤k)
    (o8 : q≠"vmm_3" ∨ 1572864≤k)
    (o9 : q≠"vto_copy_3" ∨ 1572864≤k)
    (o10 : q≠"vmul_4" ∨ 1572864≤k)
    (o11 : q≠"vmul_5" ∨ 1572864≤k)
    (o12 : q≠"vto_copy_4" ∨ 1572864≤k)
    (o13 : q≠"vsilu_backward" ∨ 1572864≤k)
    (o14 : q≠"vto_copy_5" ∨ 1572864≤k)
    (o15 : q≠"vmm_4" ∨ 524288≤k)
    (o16 : q≠"vmm_5" ∨ 524288≤k)
    (o17 : q≠"vadd" ∨ 524288≤k)
    (o18 : q≠"out" ∨ 524288≤k)
    : t.s18.mem q k=initial.mem q k := by
  rw [frameRunOriginal18 rest t.s17 t.s18 t.r18 q k o18,
    frameRunOriginal17 rest t.s16 t.s17 t.r17 q k o17,
    frameRunOriginal16 rest t.s15 t.s16 t.r16 q k o16,
    frameRunOriginal15 rest t.s14 t.s15 t.r15 q k o15,
    frameRunOriginal14 rest t.s13 t.s14 t.r14 q k o14,
    frameRunOriginal13 rest t.s12 t.s13 t.r13 q k o13,
    frameRunOriginal12 rest t.s11 t.s12 t.r12 q k o12,
    frameRunOriginal11 rest t.s10 t.s11 t.r11 q k o11,
    frameRunOriginal10 rest t.s9 t.s10 t.r10 q k o10,
    frameRunOriginal9 rest t.s8 t.s9 t.r9 q k o9,
    frameRunOriginal8 rest t.s7 t.s8 t.r8 q k o8,
    frameRunOriginal7 rest t.s6 t.s7 t.r7 q k o7,
    frameRunOriginal6 rest t.s5 t.s6 t.r6 q k o6,
    frameRunOriginal5 rest t.s4 t.s5 t.r5 q k o5,
    frameRunOriginal4 rest t.s3 t.s4 t.r4 q k o4,
    frameRunOriginal3 rest t.s2 t.s3 t.r3 q k o3,
    frameRunOriginal2 rest t.s1 t.s2 t.r2 q k o2,
    frameRunOriginal1 rest t.s0 t.s1 t.r1 q k o1,
    frameRunOriginal0 rest initial t.s0 t.r0 q k o0]

#axiomsClean runOriginal
#axiomsClean traceSafeOriginal
#axiomsClean traceFrameOriginal
end
end VeriTile.Triton.FP.MLPBackwardDX
