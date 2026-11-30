import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dot
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense0
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense1
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense2
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense3
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense4
import bench.pretrain_kernels.tasks.local_rope_interleave_dx.Proofs.FP.Dense5

namespace VeriTile.Triton.FP.RopeInterleaveDXPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 19000000
set_option linter.unusedSimpArgs false

structure Caps (b : RegionName→Nat) : Prop where
  input0 : 524288≤b "input0"
  out : 524288≤b "out"
  vto_copy : 64≤b "vto_copy"
  vdiv : 64≤b "vdiv"
  vpow_1 : 64≤b "vpow_1"
  vreciprocal : 64≤b "vreciprocal"
  vmul : 64≤b "vmul"
  vto_copy_2 : 128≤b "vto_copy_2"
  vbmm : 8192≤b "vbmm"
  vcat_1 : 16384≤b "vcat_1"
  vcos : 16384≤b "vcos"
  vmul_3 : 16384≤b "vmul_3"
  vsin : 16384≤b "vsin"
  vmul_4 : 16384≤b "vmul_4"
  vto_copy_3 : 16384≤b "vto_copy_3"
  vto_copy_4 : 16384≤b "vto_copy_4"
  vmul_13 : 262144≤b "vmul_13"
  vmul_14 : 262144≤b "vmul_14"
  vneg : 262144≤b "vneg"
  vmul_15 : 262144≤b "vmul_15"
  vadd_2 : 262144≤b "vadd_2"
  vmul_16 : 262144≤b "vmul_16"
  vadd_3 : 262144≤b "vadd_3"
  vslice_backward : 524288≤b "vslice_backward"
  vslice_backward_1 : 524288≤b "vslice_backward_1"
  vadd_4 : 524288≤b "vadd_4"

theorem execute0 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal0.surfaceBody s t := by
  simpa only [widthOriginal0_exact] using
    traceOriginal0 rest 64 s b  c.vto_copy

theorem execute1 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal1.surfaceBody s t := by
  simpa only [widthOriginal1_exact] using
    traceOriginal1 rest 64 s b c.vto_copy (by decide) c.vdiv

theorem execute2 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal2.surfaceBody s t := by
  simpa only [widthOriginal2_exact] using
    traceOriginal2 rest 64 s b c.vdiv (by decide) c.vpow_1

theorem execute3 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal3.surfaceBody s t := by
  simpa only [widthOriginal3_exact] using
    traceOriginal3 rest 64 s b c.vpow_1 (by decide) c.vreciprocal

theorem execute4 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal4.surfaceBody s t := by
  simpa only [widthOriginal4_exact] using
    traceOriginal4 rest 64 s b c.vreciprocal (by decide) c.vmul

theorem execute5 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal5.surfaceBody s t := by
  simpa only [widthOriginal5_exact] using
    traceOriginal5 rest 128 s b  c.vto_copy_2

theorem execute7 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal7.surfaceBody s t := by
  simpa only [widthOriginal7_exact] using
    traceOriginal7 rest 16384 s b c.vbmm c.vbmm c.vcat_1

theorem execute8 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal8.surfaceBody s t := by
  simpa only [widthOriginal8_exact] using
    traceOriginal8 rest 16384 s b c.vcat_1 c.vcos

theorem execute9 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal9.surfaceBody s t := by
  simpa only [widthOriginal9_exact] using
    traceOriginal9 rest 16384 s b c.vcos c.vmul_3

theorem execute10 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal10.surfaceBody s t := by
  simpa only [widthOriginal10_exact] using
    traceOriginal10 rest 16384 s b c.vcat_1 c.vsin

theorem execute11 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal11.surfaceBody s t := by
  simpa only [widthOriginal11_exact] using
    traceOriginal11 rest 16384 s b c.vsin c.vmul_4

theorem execute12 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal12.surfaceBody s t := by
  simpa only [widthOriginal12_exact] using
    traceOriginal12 rest 16384 s b c.vmul_3 c.vto_copy_3

theorem execute13 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal13.surfaceBody s t := by
  simpa only [widthOriginal13_exact] using
    traceOriginal13 rest 16384 s b c.vmul_4 c.vto_copy_4

theorem execute14 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal14.surfaceBody s t := by
  simpa only [widthOriginal14_exact] using
    traceOriginal14 rest 262144 s b c.input0 c.vto_copy_4 c.vmul_13

theorem execute15 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal15.surfaceBody s t := by
  simpa only [widthOriginal15_exact] using
    traceOriginal15 rest 262144 s b c.input0 c.vto_copy_3 c.vmul_14

theorem execute16 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal16.surfaceBody s t := by
  simpa only [widthOriginal16_exact] using
    traceOriginal16 rest 262144 s b c.input0 c.vneg

theorem execute17 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal17.surfaceBody s t := by
  simpa only [widthOriginal17_exact] using
    traceOriginal17 rest 262144 s b c.vneg c.vto_copy_4 c.vmul_15

theorem execute18 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal18.surfaceBody s t := by
  simpa only [widthOriginal18_exact] using
    traceOriginal18 rest 262144 s b c.vmul_14 c.vmul_15 c.vadd_2

theorem execute19 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal19.surfaceBody s t := by
  simpa only [widthOriginal19_exact] using
    traceOriginal19 rest 262144 s b c.input0 c.vto_copy_3 c.vmul_16

theorem execute20 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal20.surfaceBody s t := by
  simpa only [widthOriginal20_exact] using
    traceOriginal20 rest 262144 s b c.vmul_13 c.vmul_16 c.vadd_3

theorem execute21 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal21.surfaceBody s t := by
  simpa only [widthOriginal21_exact] using
    traceOriginal21 rest 524288 s b c.vadd_2 c.vslice_backward

theorem execute22 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal22.surfaceBody s t := by
  simpa only [widthOriginal22_exact] using
    traceOriginal22 rest 524288 s b c.vadd_3 c.vslice_backward_1

theorem execute23 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal23.surfaceBody s t := by
  simpa only [widthOriginal23_exact] using
    traceOriginal23 rest 524288 s b c.vslice_backward c.vslice_backward_1 c.vadd_4

theorem execute24 (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b stageOriginal24.surfaceBody s t := by
  simpa only [widthOriginal24_exact] using
    traceOriginal24 rest 524288 s b c.vadd_4 c.out

attribute [local irreducible] ComputeKernel.surfaceBody in
theorem execute_original (rest : Algebra Word) (b : RegionName→Nat) (c : Caps b) (s : State Word) :
    ∃ t, Trace (model rest) b VeriTile.Bench.PretrainKernels.local_rope_interleave_dx.Kernels.original.surfaceBody s t := by
  obtain ⟨s0,t0⟩ := execute0 rest b c s
  obtain ⟨s1,t1⟩ := execute1 rest b c s0
  obtain ⟨s2,t2⟩ := execute2 rest b c s1
  obtain ⟨s3,t3⟩ := execute3 rest b c s2
  obtain ⟨s4,t4⟩ := execute4 rest b c s3
  obtain ⟨s5,t5⟩ := execute5 rest b c s4
  obtain ⟨s6,t6⟩ := run_dot rest s5 b c.vmul c.vto_copy_2 c.vbmm
  obtain ⟨s7,t7⟩ := execute7 rest b c s6
  obtain ⟨s8,t8⟩ := execute8 rest b c s7
  obtain ⟨s9,t9⟩ := execute9 rest b c s8
  obtain ⟨s10,t10⟩ := execute10 rest b c s9
  obtain ⟨s11,t11⟩ := execute11 rest b c s10
  obtain ⟨s12,t12⟩ := execute12 rest b c s11
  obtain ⟨s13,t13⟩ := execute13 rest b c s12
  obtain ⟨s14,t14⟩ := execute14 rest b c s13
  obtain ⟨s15,t15⟩ := execute15 rest b c s14
  obtain ⟨s16,t16⟩ := execute16 rest b c s15
  obtain ⟨s17,t17⟩ := execute17 rest b c s16
  obtain ⟨s18,t18⟩ := execute18 rest b c s17
  obtain ⟨s19,t19⟩ := execute19 rest b c s18
  obtain ⟨s20,t20⟩ := execute20 rest b c s19
  obtain ⟨s21,t21⟩ := execute21 rest b c s20
  obtain ⟨s22,t22⟩ := execute22 rest b c s21
  obtain ⟨s23,t23⟩ := execute23 rest b c s22
  obtain ⟨s24,t24⟩ := execute24 rest b c s23
  simp only [original_source,List.append_assoc]
  exact ⟨s24,t0.concat (t1.concat (t2.concat (t3.concat (t4.concat (t5.concat (t6.concat (t7.concat (t8.concat (t9.concat (t10.concat (t11.concat (t12.concat (t13.concat (t14.concat (t15.concat (t16.concat (t17.concat (t18.concat (t19.concat (t20.concat (t21.concat (t22.concat (t23.concat (t24))))))))))))))))))))))))⟩

#axiomsClean execute_original
end
end VeriTile.Triton.FP.RopeInterleaveDXPair
