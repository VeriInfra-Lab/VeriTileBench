import bench.pretrain_kernels.tasks.local_cross_entropy_dx.Proofs.FP.OriginalExec
import bench.pretrain_kernels.tasks.local_cross_entropy_dx.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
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
  s19 : State Carrier
  s20 : State Carrier
  s21 : State Carrier
  s22 : State Carrier
  s23 : State Carrier
  s24 : State Carrier
  s25 : State Carrier
  s26 : State Carrier
  s27 : State Carrier
  h0 : run (model rest) (originalStage0 262144).surfaceBody initial=some s0
  h1 : run (model rest) (originalStage1 256).surfaceBody s0=some s1
  h2 : run (model rest) (originalStage2 256).surfaceBody s1=some s2
  h3 : run (model rest) (originalStage3 262144).surfaceBody s2=some s3
  h4 : run (model rest) (originalStage4 262144).surfaceBody s3=some s4
  h5 : run (model rest) (originalStage5 256).surfaceBody s4=some s5
  h6 : run (model rest) (originalStage6 256).surfaceBody s5=some s6
  h7 : run (model rest) (originalStage7 256).surfaceBody s6=some s7
  h8 : run (model rest) (originalStage8 256).surfaceBody s7=some s8
  h9 : run (model rest) (originalStage9 262144).surfaceBody s8=some s9
  h10 : run (model rest) (originalStage10 262144).surfaceBody s9=some s10
  h11 : run (model rest) (originalStage11 256).surfaceBody s10=some s11
  h12 : run (model rest) (originalStage12 262144).surfaceBody s11=some s12
  h13 : run (model rest) (originalStage13 262144).surfaceBody s12=some s13
  h14 : run (model rest) (originalStage14 256).surfaceBody s13=some s14
  h15 : run (model rest) (originalStage15 256).surfaceBody s14=some s15
  h16 : run (model rest) (originalStage16 262144).surfaceBody s15=some s16
  h17 : run (model rest) (originalStage17 256).surfaceBody s16=some s17
  h18 : run (model rest) (originalStage18 256).surfaceBody s17=some s18
  h19 : run (model rest) (originalStage19 256).surfaceBody s18=some s19
  h20 : run (model rest) (originalStage20 262144).surfaceBody s19=some s20
  h21 : run (model rest) (originalStage21 262144).surfaceBody s20=some s21
  h22 : run (model rest) (originalStage22 256).surfaceBody s21=some s22
  h23 : run (model rest) (originalStage23 256).surfaceBody s22=some s23
  h24 : run (model rest) (originalStage24 262144).surfaceBody s23=some s24
  h25 : run (model rest) (originalStage25 262144).surfaceBody s24=some s25
  h26 : run (model rest) (originalStage26 262144).surfaceBody s25=some s26
  h27 : run (model rest) (originalStage27 262144).surfaceBody s26=some s27

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := originalStage0Exec rest 262144 initial
  obtain ⟨s1,h1⟩ := originalStage1Exec rest 256 s0
  obtain ⟨s2,h2⟩ := originalStage2Exec rest 256 s1
  obtain ⟨s3,h3⟩ := originalStage3Exec rest 262144 s2
  obtain ⟨s4,h4⟩ := originalStage4Exec rest 262144 s3
  obtain ⟨s5,h5⟩ := originalStage5Exec rest 256 s4
  obtain ⟨s6,h6⟩ := originalStage6Exec rest 256 s5
  obtain ⟨s7,h7⟩ := originalStage7Exec rest 256 s6
  obtain ⟨s8,h8⟩ := originalStage8Exec rest 256 s7
  obtain ⟨s9,h9⟩ := originalStage9Exec rest 262144 s8
  obtain ⟨s10,h10⟩ := originalStage10Exec rest 262144 s9
  obtain ⟨s11,h11⟩ := originalStage11Exec rest 256 s10
  obtain ⟨s12,h12⟩ := originalStage12Exec rest 262144 s11
  obtain ⟨s13,h13⟩ := originalStage13Exec rest 262144 s12
  obtain ⟨s14,h14⟩ := originalStage14Exec rest 256 s13
  obtain ⟨s15,h15⟩ := originalStage15Exec rest 256 s14
  obtain ⟨s16,h16⟩ := originalStage16Exec rest 262144 s15
  obtain ⟨s17,h17⟩ := originalStage17Exec rest 256 s16
  obtain ⟨s18,h18⟩ := originalStage18Exec rest 256 s17
  obtain ⟨s19,h19⟩ := originalStage19Exec rest 256 s18
  obtain ⟨s20,h20⟩ := originalStage20Exec rest 262144 s19
  obtain ⟨s21,h21⟩ := originalStage21Exec rest 262144 s20
  obtain ⟨s22,h22⟩ := originalStage22Exec rest 256 s21
  obtain ⟨s23,h23⟩ := originalStage23Exec rest 256 s22
  obtain ⟨s24,h24⟩ := originalStage24Exec rest 262144 s23
  obtain ⟨s25,h25⟩ := originalStage25Exec rest 262144 s24
  obtain ⟨s26,h26⟩ := originalStage26Exec rest 262144 s25
  obtain ⟨s27,h27⟩ := originalStage27Exec rest 262144 s26
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩

theorem original_run (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial) :
    run (model rest)
      VeriTile.Bench.PretrainKernels.local_cross_entropy_dx.Kernels.original.surfaceBody initial =
      some trace.s27 := by
  rw [original_stages]
  simp only [List.append_assoc]
  rw [run_append,trace.h0]
  simp only [Option.bind_some]
  rw [run_append,trace.h1]
  simp only [Option.bind_some]
  rw [run_append,trace.h2]
  simp only [Option.bind_some]
  rw [run_append,trace.h3]
  simp only [Option.bind_some]
  rw [run_append,trace.h4]
  simp only [Option.bind_some]
  rw [run_append,trace.h5]
  simp only [Option.bind_some]
  rw [run_append,trace.h6]
  simp only [Option.bind_some]
  rw [run_append,trace.h7]
  simp only [Option.bind_some]
  rw [run_append,trace.h8]
  simp only [Option.bind_some]
  rw [run_append,trace.h9]
  simp only [Option.bind_some]
  rw [run_append,trace.h10]
  simp only [Option.bind_some]
  rw [run_append,trace.h11]
  simp only [Option.bind_some]
  rw [run_append,trace.h12]
  simp only [Option.bind_some]
  rw [run_append,trace.h13]
  simp only [Option.bind_some]
  rw [run_append,trace.h14]
  simp only [Option.bind_some]
  rw [run_append,trace.h15]
  simp only [Option.bind_some]
  rw [run_append,trace.h16]
  simp only [Option.bind_some]
  rw [run_append,trace.h17]
  simp only [Option.bind_some]
  rw [run_append,trace.h18]
  simp only [Option.bind_some]
  rw [run_append,trace.h19]
  simp only [Option.bind_some]
  rw [run_append,trace.h20]
  simp only [Option.bind_some]
  rw [run_append,trace.h21]
  simp only [Option.bind_some]
  rw [run_append,trace.h22]
  simp only [Option.bind_some]
  rw [run_append,trace.h23]
  simp only [Option.bind_some]
  rw [run_append,trace.h24]
  simp only [Option.bind_some]
  rw [run_append,trace.h25]
  simp only [Option.bind_some]
  rw [run_append,trace.h26]
  simp only [Option.bind_some]
  exact trace.h27

theorem original_frame_0 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vto_copy" ∨ 262144≤off) :
    trace.s0.mem reg off=initial.mem reg off := by
  exact originalStage0_frame_run rest 262144 initial trace.s0 trace.h0 reg off out

theorem original_frame_1 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vmax_1_value" ∨ 256≤off) :
    trace.s1.mem reg off=trace.s0.mem reg off := by
  exact originalStage1_frame_run rest 256 trace.s0 trace.s1 trace.h1 reg off out

theorem original_frame_2 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vmax_1_index" ∨ 256≤off) :
    trace.s2.mem reg off=trace.s1.mem reg off := by
  exact originalStage2_frame_run rest 256 trace.s1 trace.s2 trace.h2 reg off out

theorem original_frame_3 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsub" ∨ 262144≤off) :
    trace.s3.mem reg off=trace.s2.mem reg off := by
  exact originalStage3_frame_run rest 262144 trace.s2 trace.s3 trace.h3 reg off out

theorem original_frame_4 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vexp" ∨ 262144≤off) :
    trace.s4.mem reg off=trace.s3.mem reg off := by
  exact originalStage4_frame_run rest 262144 trace.s3 trace.s4 trace.h4 reg off out

theorem original_frame_5 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsum_1" ∨ 256≤off) :
    trace.s5.mem reg off=trace.s4.mem reg off := by
  exact originalStage5_frame_run rest 256 trace.s4 trace.s5 trace.h5 reg off out

theorem original_frame_6 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vto_copy_1" ∨ 256≤off) :
    trace.s6.mem reg off=trace.s5.mem reg off := by
  exact originalStage6_frame_run rest 256 trace.s5 trace.s6 trace.h6 reg off out

theorem original_frame_7 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vneg_1" ∨ 256≤off) :
    trace.s7.mem reg off=trace.s6.mem reg off := by
  exact originalStage7_frame_run rest 256 trace.s6 trace.s7 trace.h7 reg off out

theorem original_frame_8 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vneg_2" ∨ 256≤off) :
    trace.s8.mem reg off=trace.s7.mem reg off := by
  exact originalStage8_frame_run rest 256 trace.s7 trace.s8 trace.h8 reg off out

theorem original_frame_9 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsub_3" ∨ 262144≤off) :
    trace.s9.mem reg off=trace.s8.mem reg off := by
  exact originalStage9_frame_run rest 262144 trace.s8 trace.s9 trace.h9 reg off out

theorem original_frame_10 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vexp_1" ∨ 262144≤off) :
    trace.s10.mem reg off=trace.s9.mem reg off := by
  exact originalStage10_frame_run rest 262144 trace.s9 trace.s10 trace.h10 reg off out

theorem original_frame_11 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vdiv" ∨ 256≤off) :
    trace.s11.mem reg off=trace.s10.mem reg off := by
  exact originalStage11_frame_run rest 256 trace.s10 trace.s11 trace.h11 reg off out

theorem original_frame_12 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vmul" ∨ 262144≤off) :
    trace.s12.mem reg off=trace.s11.mem reg off := by
  exact originalStage12_frame_run rest 262144 trace.s11 trace.s12 trace.h12 reg off out

theorem original_frame_13 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vneg_3" ∨ 262144≤off) :
    trace.s13.mem reg off=trace.s12.mem reg off := by
  exact originalStage13_frame_run rest 262144 trace.s12 trace.s13 trace.h13 reg off out

theorem original_frame_14 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsum_2" ∨ 256≤off) :
    trace.s14.mem reg off=trace.s13.mem reg off := by
  exact originalStage14_frame_run rest 256 trace.s13 trace.s14 trace.h14 reg off out

theorem original_frame_15 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vadd" ∨ 256≤off) :
    trace.s15.mem reg off=trace.s14.mem reg off := by
  exact originalStage15_frame_run rest 256 trace.s14 trace.s15 trace.h15 reg off out

theorem original_frame_16 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vneg_4" ∨ 262144≤off) :
    trace.s16.mem reg off=trace.s15.mem reg off := by
  exact originalStage16_frame_run rest 262144 trace.s15 trace.s16 trace.h16 reg off out

theorem original_frame_17 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vscatter_add" ∨ 256≤off) :
    trace.s17.mem reg off=trace.s16.mem reg off := by
  exact originalStage17_frame_run rest 256 trace.s16 trace.s17 trace.h17 reg off out

theorem original_frame_18 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vgather_1" ∨ 256≤off) :
    trace.s18.mem reg off=trace.s17.mem reg off := by
  exact originalStage18_frame_run rest 256 trace.s17 trace.s18 trace.h18 reg off out

theorem original_frame_19 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vadd_1" ∨ 256≤off) :
    trace.s19.mem reg off=trace.s18.mem reg off := by
  exact originalStage19_frame_run rest 256 trace.s18 trace.s19 trace.h19 reg off out

theorem original_frame_20 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vadd_2" ∨ 262144≤off) :
    trace.s20.mem reg off=trace.s19.mem reg off := by
  exact originalStage20_frame_run rest 262144 trace.s19 trace.s20 trace.h20 reg off out

theorem original_frame_21 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vscatter" ∨ 262144≤off) :
    trace.s21.mem reg off=trace.s20.mem reg off := by
  exact originalStage21_frame_run rest 262144 trace.s20 trace.s21 trace.h21 reg off out

theorem original_frame_22 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vgather_2" ∨ 256≤off) :
    trace.s22.mem reg off=trace.s21.mem reg off := by
  exact originalStage22_frame_run rest 256 trace.s21 trace.s22 trace.h22 reg off out

theorem original_frame_23 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vadd_3" ∨ 256≤off) :
    trace.s23.mem reg off=trace.s22.mem reg off := by
  exact originalStage23_frame_run rest 256 trace.s22 trace.s23 trace.h23 reg off out

theorem original_frame_24 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vadd_4" ∨ 262144≤off) :
    trace.s24.mem reg off=trace.s23.mem reg off := by
  exact originalStage24_frame_run rest 262144 trace.s23 trace.s24 trace.h24 reg off out

theorem original_frame_25 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vscatter_1" ∨ 262144≤off) :
    trace.s25.mem reg off=trace.s24.mem reg off := by
  exact originalStage25_frame_run rest 262144 trace.s24 trace.s25 trace.h25 reg off out

theorem original_frame_26 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vto_copy_2" ∨ 262144≤off) :
    trace.s26.mem reg off=trace.s25.mem reg off := by
  exact originalStage26_frame_run rest 262144 trace.s25 trace.s26 trace.h26 reg off out

theorem original_frame_27 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"out" ∨ 262144≤off) :
    trace.s27.mem reg off=trace.s26.mem reg off := by
  exact originalStage27_frame_run rest 262144 trace.s26 trace.s27 trace.h27 reg off out


theorem original_frame (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat)
    (h0 : reg≠"vto_copy" ∨ 262144≤off)
    (h1 : reg≠"vmax_1_value" ∨ 256≤off)
    (h2 : reg≠"vmax_1_index" ∨ 256≤off)
    (h3 : reg≠"vsub" ∨ 262144≤off)
    (h4 : reg≠"vexp" ∨ 262144≤off)
    (h5 : reg≠"vsum_1" ∨ 256≤off)
    (h6 : reg≠"vto_copy_1" ∨ 256≤off)
    (h7 : reg≠"vneg_1" ∨ 256≤off)
    (h8 : reg≠"vneg_2" ∨ 256≤off)
    (h9 : reg≠"vsub_3" ∨ 262144≤off)
    (h10 : reg≠"vexp_1" ∨ 262144≤off)
    (h11 : reg≠"vdiv" ∨ 256≤off)
    (h12 : reg≠"vmul" ∨ 262144≤off)
    (h13 : reg≠"vneg_3" ∨ 262144≤off)
    (h14 : reg≠"vsum_2" ∨ 256≤off)
    (h15 : reg≠"vadd" ∨ 256≤off)
    (h16 : reg≠"vneg_4" ∨ 262144≤off)
    (h17 : reg≠"vscatter_add" ∨ 256≤off)
    (h18 : reg≠"vgather_1" ∨ 256≤off)
    (h19 : reg≠"vadd_1" ∨ 256≤off)
    (h20 : reg≠"vadd_2" ∨ 262144≤off)
    (h21 : reg≠"vscatter" ∨ 262144≤off)
    (h22 : reg≠"vgather_2" ∨ 256≤off)
    (h23 : reg≠"vadd_3" ∨ 256≤off)
    (h24 : reg≠"vadd_4" ∨ 262144≤off)
    (h25 : reg≠"vscatter_1" ∨ 262144≤off)
    (h26 : reg≠"vto_copy_2" ∨ 262144≤off)
    (h27 : reg≠"out" ∨ 262144≤off)
    : trace.s27.mem reg off=initial.mem reg off := by
  rw [original_frame_27 rest initial trace reg off h27,
    original_frame_26 rest initial trace reg off h26,
    original_frame_25 rest initial trace reg off h25,
    original_frame_24 rest initial trace reg off h24,
    original_frame_23 rest initial trace reg off h23,
    original_frame_22 rest initial trace reg off h22,
    original_frame_21 rest initial trace reg off h21,
    original_frame_20 rest initial trace reg off h20,
    original_frame_19 rest initial trace reg off h19,
    original_frame_18 rest initial trace reg off h18,
    original_frame_17 rest initial trace reg off h17,
    original_frame_16 rest initial trace reg off h16,
    original_frame_15 rest initial trace reg off h15,
    original_frame_14 rest initial trace reg off h14,
    original_frame_13 rest initial trace reg off h13,
    original_frame_12 rest initial trace reg off h12,
    original_frame_11 rest initial trace reg off h11,
    original_frame_10 rest initial trace reg off h10,
    original_frame_9 rest initial trace reg off h9,
    original_frame_8 rest initial trace reg off h8,
    original_frame_7 rest initial trace reg off h7,
    original_frame_6 rest initial trace reg off h6,
    original_frame_5 rest initial trace reg off h5,
    original_frame_4 rest initial trace reg off h4,
    original_frame_3 rest initial trace reg off h3,
    original_frame_2 rest initial trace reg off h2,
    original_frame_1 rest initial trace reg off h1,
    original_frame_0 rest initial trace reg off h0]

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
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
  h0 : run (model rest) (candidateStage0 262144).surfaceBody initial=some s0
  h1 : run (model rest) (candidateStage1 256).surfaceBody s0=some s1
  h2 : run (model rest) (candidateStage2 256).surfaceBody s1=some s2
  h3 : run (model rest) (candidateStage3 262144).surfaceBody s2=some s3
  h4 : run (model rest) (candidateStage4 262144).surfaceBody s3=some s4
  h5 : run (model rest) (candidateStage5 256).surfaceBody s4=some s5
  h6 : run (model rest) (candidateStage6 256).surfaceBody s5=some s6
  h7 : run (model rest) (candidateStage7 262144).surfaceBody s6=some s7
  h8 : run (model rest) (candidateStage8 262144).surfaceBody s7=some s8
  h9 : run (model rest) (candidateStage9 262144).surfaceBody s8=some s9
  h10 : run (model rest) (candidateStage10 262144).surfaceBody s9=some s10
  h11 : run (model rest) (candidateStage11 262144).surfaceBody s10=some s11
  h12 : run (model rest) (candidateStage12 262144).surfaceBody s11=some s12
  h13 : run (model rest) (candidateStage13 262144).surfaceBody s12=some s13
  h14 : run (model rest) (candidateStage14 256).surfaceBody s13=some s14
  h15 : run (model rest) (candidateStage15 262144).surfaceBody s14=some s15
  h16 : run (model rest) (candidateStage16 262144).surfaceBody s15=some s16
  h17 : run (model rest) (candidateStage17 262144).surfaceBody s16=some s17
  h18 : run (model rest) (candidateStage18 262144).surfaceBody s17=some s18

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidateStage0Exec rest 262144 initial
  obtain ⟨s1,h1⟩ := candidateStage1Exec rest 256 s0
  obtain ⟨s2,h2⟩ := candidateStage2Exec rest 256 s1
  obtain ⟨s3,h3⟩ := candidateStage3Exec rest 262144 s2
  obtain ⟨s4,h4⟩ := candidateStage4Exec rest 262144 s3
  obtain ⟨s5,h5⟩ := candidateStage5Exec rest 256 s4
  obtain ⟨s6,h6⟩ := candidateStage6Exec rest 256 s5
  obtain ⟨s7,h7⟩ := candidateStage7Exec rest 262144 s6
  obtain ⟨s8,h8⟩ := candidateStage8Exec rest 262144 s7
  obtain ⟨s9,h9⟩ := candidateStage9Exec rest 262144 s8
  obtain ⟨s10,h10⟩ := candidateStage10Exec rest 262144 s9
  obtain ⟨s11,h11⟩ := candidateStage11Exec rest 262144 s10
  obtain ⟨s12,h12⟩ := candidateStage12Exec rest 262144 s11
  obtain ⟨s13,h13⟩ := candidateStage13Exec rest 262144 s12
  obtain ⟨s14,h14⟩ := candidateStage14Exec rest 256 s13
  obtain ⟨s15,h15⟩ := candidateStage15Exec rest 262144 s14
  obtain ⟨s16,h16⟩ := candidateStage16Exec rest 262144 s15
  obtain ⟨s17,h17⟩ := candidateStage17Exec rest 262144 s16
  obtain ⟨s18,h18⟩ := candidateStage18Exec rest 262144 s17
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩

theorem candidate_run (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial) :
    run (model rest)
      VeriTile.Bench.PretrainKernels.local_cross_entropy_dx.Kernels.candidate.surfaceBody initial =
      some trace.s18 := by
  rw [candidate_stages]
  simp only [List.append_assoc]
  rw [run_append,trace.h0]
  simp only [Option.bind_some]
  rw [run_append,trace.h1]
  simp only [Option.bind_some]
  rw [run_append,trace.h2]
  simp only [Option.bind_some]
  rw [run_append,trace.h3]
  simp only [Option.bind_some]
  rw [run_append,trace.h4]
  simp only [Option.bind_some]
  rw [run_append,trace.h5]
  simp only [Option.bind_some]
  rw [run_append,trace.h6]
  simp only [Option.bind_some]
  rw [run_append,trace.h7]
  simp only [Option.bind_some]
  rw [run_append,trace.h8]
  simp only [Option.bind_some]
  rw [run_append,trace.h9]
  simp only [Option.bind_some]
  rw [run_append,trace.h10]
  simp only [Option.bind_some]
  rw [run_append,trace.h11]
  simp only [Option.bind_some]
  rw [run_append,trace.h12]
  simp only [Option.bind_some]
  rw [run_append,trace.h13]
  simp only [Option.bind_some]
  rw [run_append,trace.h14]
  simp only [Option.bind_some]
  rw [run_append,trace.h15]
  simp only [Option.bind_some]
  rw [run_append,trace.h16]
  simp only [Option.bind_some]
  rw [run_append,trace.h17]
  simp only [Option.bind_some]
  exact trace.h18

theorem candidate_frame_0 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vto_copy" ∨ 262144≤off) :
    trace.s0.mem reg off=initial.mem reg off := by
  exact candidateStage0_frame_run rest 262144 initial trace.s0 trace.h0 reg off out

theorem candidate_frame_1 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vmax_1_value" ∨ 256≤off) :
    trace.s1.mem reg off=trace.s0.mem reg off := by
  exact candidateStage1_frame_run rest 256 trace.s0 trace.s1 trace.h1 reg off out

theorem candidate_frame_2 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vmax_1_index" ∨ 256≤off) :
    trace.s2.mem reg off=trace.s1.mem reg off := by
  exact candidateStage2_frame_run rest 256 trace.s1 trace.s2 trace.h2 reg off out

theorem candidate_frame_3 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub" ∨ 262144≤off) :
    trace.s3.mem reg off=trace.s2.mem reg off := by
  exact candidateStage3_frame_run rest 262144 trace.s2 trace.s3 trace.h3 reg off out

theorem candidate_frame_4 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vexp" ∨ 262144≤off) :
    trace.s4.mem reg off=trace.s3.mem reg off := by
  exact candidateStage4_frame_run rest 262144 trace.s3 trace.s4 trace.h4 reg off out

theorem candidate_frame_5 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsum_1" ∨ 256≤off) :
    trace.s5.mem reg off=trace.s4.mem reg off := by
  exact candidateStage5_frame_run rest 256 trace.s4 trace.s5 trace.h5 reg off out

theorem candidate_frame_6 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vto_copy_1" ∨ 256≤off) :
    trace.s6.mem reg off=trace.s5.mem reg off := by
  exact candidateStage6_frame_run rest 256 trace.s5 trace.s6 trace.h6 reg off out

theorem candidate_frame_7 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vto_copy_2" ∨ 262144≤off) :
    trace.s7.mem reg off=trace.s6.mem reg off := by
  exact candidateStage7_frame_run rest 262144 trace.s6 trace.s7 trace.h7 reg off out

theorem candidate_frame_8 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub_3" ∨ 262144≤off) :
    trace.s8.mem reg off=trace.s7.mem reg off := by
  exact candidateStage8_frame_run rest 262144 trace.s7 trace.s8 trace.h8 reg off out

theorem candidate_frame_9 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vexp_1" ∨ 262144≤off) :
    trace.s9.mem reg off=trace.s8.mem reg off := by
  exact candidateStage9_frame_run rest 262144 trace.s8 trace.s9 trace.h9 reg off out

theorem candidate_frame_10 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vdiv" ∨ 262144≤off) :
    trace.s10.mem reg off=trace.s9.mem reg off := by
  exact candidateStage10_frame_run rest 262144 trace.s9 trace.s10 trace.h10 reg off out

theorem candidate_frame_11 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_veq" ∨ 262144≤off) :
    trace.s11.mem reg off=trace.s10.mem reg off := by
  exact candidateStage11_frame_run rest 262144 trace.s10 trace.s11 trace.h11 reg off out

theorem candidate_frame_12 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub_4" ∨ 262144≤off) :
    trace.s12.mem reg off=trace.s11.mem reg off := by
  exact candidateStage12_frame_run rest 262144 trace.s11 trace.s12 trace.h12 reg off out

theorem candidate_frame_13 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vwhere_1" ∨ 262144≤off) :
    trace.s13.mem reg off=trace.s12.mem reg off := by
  exact candidateStage13_frame_run rest 262144 trace.s12 trace.s13 trace.h13 reg off out

theorem candidate_frame_14 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vne_1" ∨ 256≤off) :
    trace.s14.mem reg off=trace.s13.mem reg off := by
  exact candidateStage14_frame_run rest 256 trace.s13 trace.s14 trace.h14 reg off out

theorem candidate_frame_15 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vmul" ∨ 262144≤off) :
    trace.s15.mem reg off=trace.s14.mem reg off := by
  exact candidateStage15_frame_run rest 262144 trace.s14 trace.s15 trace.h15 reg off out

theorem candidate_frame_16 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vwhere_2" ∨ 262144≤off) :
    trace.s16.mem reg off=trace.s15.mem reg off := by
  exact candidateStage16_frame_run rest 262144 trace.s15 trace.s16 trace.h16 reg off out

theorem candidate_frame_17 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vto_copy_3" ∨ 262144≤off) :
    trace.s17.mem reg off=trace.s16.mem reg off := by
  exact candidateStage17_frame_run rest 262144 trace.s16 trace.s17 trace.h17 reg off out

theorem candidate_frame_18 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"out" ∨ 262144≤off) :
    trace.s18.mem reg off=trace.s17.mem reg off := by
  exact candidateStage18_frame_run rest 262144 trace.s17 trace.s18 trace.h18 reg off out


theorem candidate_frame (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat)
    (h0 : reg≠"candidate_vto_copy" ∨ 262144≤off)
    (h1 : reg≠"candidate_vmax_1_value" ∨ 256≤off)
    (h2 : reg≠"candidate_vmax_1_index" ∨ 256≤off)
    (h3 : reg≠"candidate_vsub" ∨ 262144≤off)
    (h4 : reg≠"candidate_vexp" ∨ 262144≤off)
    (h5 : reg≠"candidate_vsum_1" ∨ 256≤off)
    (h6 : reg≠"candidate_vto_copy_1" ∨ 256≤off)
    (h7 : reg≠"candidate_vto_copy_2" ∨ 262144≤off)
    (h8 : reg≠"candidate_vsub_3" ∨ 262144≤off)
    (h9 : reg≠"candidate_vexp_1" ∨ 262144≤off)
    (h10 : reg≠"candidate_vdiv" ∨ 262144≤off)
    (h11 : reg≠"candidate_veq" ∨ 262144≤off)
    (h12 : reg≠"candidate_vsub_4" ∨ 262144≤off)
    (h13 : reg≠"candidate_vwhere_1" ∨ 262144≤off)
    (h14 : reg≠"candidate_vne_1" ∨ 256≤off)
    (h15 : reg≠"candidate_vmul" ∨ 262144≤off)
    (h16 : reg≠"candidate_vwhere_2" ∨ 262144≤off)
    (h17 : reg≠"candidate_vto_copy_3" ∨ 262144≤off)
    (h18 : reg≠"out" ∨ 262144≤off)
    : trace.s18.mem reg off=initial.mem reg off := by
  rw [candidate_frame_18 rest initial trace reg off h18,
    candidate_frame_17 rest initial trace reg off h17,
    candidate_frame_16 rest initial trace reg off h16,
    candidate_frame_15 rest initial trace reg off h15,
    candidate_frame_14 rest initial trace reg off h14,
    candidate_frame_13 rest initial trace reg off h13,
    candidate_frame_12 rest initial trace reg off h12,
    candidate_frame_11 rest initial trace reg off h11,
    candidate_frame_10 rest initial trace reg off h10,
    candidate_frame_9 rest initial trace reg off h9,
    candidate_frame_8 rest initial trace reg off h8,
    candidate_frame_7 rest initial trace reg off h7,
    candidate_frame_6 rest initial trace reg off h6,
    candidate_frame_5 rest initial trace reg off h5,
    candidate_frame_4 rest initial trace reg off h4,
    candidate_frame_3 rest initial trace reg off h3,
    candidate_frame_2 rest initial trace reg off h2,
    candidate_frame_1 rest initial trace reg off h1,
    candidate_frame_0 rest initial trace reg off h0]

end
end VeriTile.Triton.FP.LocalCrossEntropyDX
