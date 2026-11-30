import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.OriginalExec
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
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
  h0 : run (model rest) (originalStage0 256).surfaceBody initial=some s0
  h1 : run (model rest) (originalStage1 256).surfaceBody s0=some s1
  h2 : run (model rest) (originalStage2 256).surfaceBody s1=some s2
  h3 : run (model rest) (originalStage3 262144).surfaceBody s2=some s3
  h4 : run (model rest) (originalStage4 256).surfaceBody s3=some s4
  h5 : run (model rest) (originalStage5 256).surfaceBody s4=some s5
  h6 : run (model rest) (originalStage6 262144).surfaceBody s5=some s6
  h7 : run (model rest) (originalStage7 262144).surfaceBody s6=some s7
  h8 : run (model rest) (originalStage8 256).surfaceBody s7=some s8
  h9 : run (model rest) (originalStage9 256).surfaceBody s8=some s9
  h10 : run (model rest) (originalStage10 256).surfaceBody s9=some s10
  h11 : run (model rest) (originalStage11 256).surfaceBody s10=some s11
  h12 : run (model rest) (originalStage12 256).surfaceBody s11=some s12
  h13 : run (model rest) (originalStage13 256).surfaceBody s12=some s13
  h14 : run (model rest) (originalStage14 256).surfaceBody s13=some s14
  h15 : run (model rest) (originalStage15 256).surfaceBody s14=some s15

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := originalStage0Exec rest 256 initial
  obtain ⟨s1,h1⟩ := originalStage1Exec rest 256 s0
  obtain ⟨s2,h2⟩ := originalStage2Exec rest 256 s1
  obtain ⟨s3,h3⟩ := originalStage3Exec rest 262144 s2
  obtain ⟨s4,h4⟩ := originalStage4Exec rest 256 s3
  obtain ⟨s5,h5⟩ := originalStage5Exec rest 256 s4
  obtain ⟨s6,h6⟩ := originalStage6Exec rest 262144 s5
  obtain ⟨s7,h7⟩ := originalStage7Exec rest 262144 s6
  obtain ⟨s8,h8⟩ := originalStage8Exec rest 256 s7
  obtain ⟨s9,h9⟩ := originalStage9Exec rest 256 s8
  obtain ⟨s10,h10⟩ := originalStage10Exec rest 256 s9
  obtain ⟨s11,h11⟩ := originalStage11Exec rest 256 s10
  obtain ⟨s12,h12⟩ := originalStage12Exec rest 256 s11
  obtain ⟨s13,h13⟩ := originalStage13Exec rest 256 s12
  obtain ⟨s14,h14⟩ := originalStage14Exec rest 256 s13
  obtain ⟨s15,h15⟩ := originalStage15Exec rest 256 s14
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

theorem original_run (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial) :
    run (model rest)
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.original.surfaceBody initial =
      some trace.s15 := by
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
  exact trace.h15

theorem original_frame_0 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vge" ∨ 256≤off) :
    trace.s0.mem reg off=initial.mem reg off := by
  exact originalStage0_frame_run rest 256 initial trace.s0 trace.h0 reg off out

theorem original_frame_1 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vwhere" ∨ 256≤off) :
    trace.s1.mem reg off=trace.s0.mem reg off := by
  exact originalStage1_frame_run rest 256 trace.s0 trace.s1 trace.h1 reg off out

theorem original_frame_2 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vwhere_1" ∨ 256≤off) :
    trace.s2.mem reg off=trace.s1.mem reg off := by
  exact originalStage2_frame_run rest 256 trace.s1 trace.s2 trace.h2 reg off out

theorem original_frame_3 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vto_copy" ∨ 262144≤off) :
    trace.s3.mem reg off=trace.s2.mem reg off := by
  exact originalStage3_frame_run rest 262144 trace.s2 trace.s3 trace.h3 reg off out

theorem original_frame_4 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vmax_1_value" ∨ 256≤off) :
    trace.s4.mem reg off=trace.s3.mem reg off := by
  exact originalStage4_frame_run rest 256 trace.s3 trace.s4 trace.h4 reg off out

theorem original_frame_5 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vmax_1_index" ∨ 256≤off) :
    trace.s5.mem reg off=trace.s4.mem reg off := by
  exact originalStage5_frame_run rest 256 trace.s4 trace.s5 trace.h5 reg off out

theorem original_frame_6 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsub" ∨ 262144≤off) :
    trace.s6.mem reg off=trace.s5.mem reg off := by
  exact originalStage6_frame_run rest 262144 trace.s5 trace.s6 trace.h6 reg off out

theorem original_frame_7 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vexp" ∨ 262144≤off) :
    trace.s7.mem reg off=trace.s6.mem reg off := by
  exact originalStage7_frame_run rest 262144 trace.s6 trace.s7 trace.h7 reg off out

theorem original_frame_8 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsum_1" ∨ 256≤off) :
    trace.s8.mem reg off=trace.s7.mem reg off := by
  exact originalStage8_frame_run rest 256 trace.s7 trace.s8 trace.h8 reg off out

theorem original_frame_9 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vlog" ∨ 256≤off) :
    trace.s9.mem reg off=trace.s8.mem reg off := by
  exact originalStage9_frame_run rest 256 trace.s8 trace.s9 trace.h9 reg off out

theorem original_frame_10 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vgather" ∨ 256≤off) :
    trace.s10.mem reg off=trace.s9.mem reg off := by
  exact originalStage10_frame_run rest 256 trace.s9 trace.s10 trace.h10 reg off out

theorem original_frame_11 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsub_1" ∨ 256≤off) :
    trace.s11.mem reg off=trace.s10.mem reg off := by
  exact originalStage11_frame_run rest 256 trace.s10 trace.s11 trace.h11 reg off out

theorem original_frame_12 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vsub_2" ∨ 256≤off) :
    trace.s12.mem reg off=trace.s11.mem reg off := by
  exact originalStage12_frame_run rest 256 trace.s11 trace.s12 trace.h12 reg off out

theorem original_frame_13 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vneg" ∨ 256≤off) :
    trace.s13.mem reg off=trace.s12.mem reg off := by
  exact originalStage13_frame_run rest 256 trace.s12 trace.s13 trace.h13 reg off out

theorem original_frame_14 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"vwhere_2" ∨ 256≤off) :
    trace.s14.mem reg off=trace.s13.mem reg off := by
  exact originalStage14_frame_run rest 256 trace.s13 trace.s14 trace.h14 reg off out

theorem original_frame_15 (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"out" ∨ 256≤off) :
    trace.s15.mem reg off=trace.s14.mem reg off := by
  exact originalStage15_frame_run rest 256 trace.s14 trace.s15 trace.h15 reg off out


theorem original_frame (rest : Algebra Carrier) (initial : State Carrier) (trace : OriginalTrace rest initial)
    (reg : RegionName) (off : Nat)
    (h0 : reg≠"vge" ∨ 256≤off)
    (h1 : reg≠"vwhere" ∨ 256≤off)
    (h2 : reg≠"vwhere_1" ∨ 256≤off)
    (h3 : reg≠"vto_copy" ∨ 262144≤off)
    (h4 : reg≠"vmax_1_value" ∨ 256≤off)
    (h5 : reg≠"vmax_1_index" ∨ 256≤off)
    (h6 : reg≠"vsub" ∨ 262144≤off)
    (h7 : reg≠"vexp" ∨ 262144≤off)
    (h8 : reg≠"vsum_1" ∨ 256≤off)
    (h9 : reg≠"vlog" ∨ 256≤off)
    (h10 : reg≠"vgather" ∨ 256≤off)
    (h11 : reg≠"vsub_1" ∨ 256≤off)
    (h12 : reg≠"vsub_2" ∨ 256≤off)
    (h13 : reg≠"vneg" ∨ 256≤off)
    (h14 : reg≠"vwhere_2" ∨ 256≤off)
    (h15 : reg≠"out" ∨ 256≤off)
    : trace.s15.mem reg off=initial.mem reg off := by
  rw [original_frame_15 rest initial trace reg off h15,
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
  h0 : run (model rest) (candidateStage0 256).surfaceBody initial=some s0
  h1 : run (model rest) (candidateStage1 256).surfaceBody s0=some s1
  h2 : run (model rest) (candidateStage2 262144).surfaceBody s1=some s2
  h3 : run (model rest) (candidateStage3 256).surfaceBody s2=some s3
  h4 : run (model rest) (candidateStage4 256).surfaceBody s3=some s4
  h5 : run (model rest) (candidateStage5 256).surfaceBody s4=some s5
  h6 : run (model rest) (candidateStage6 262144).surfaceBody s5=some s6
  h7 : run (model rest) (candidateStage7 262144).surfaceBody s6=some s7
  h8 : run (model rest) (candidateStage8 256).surfaceBody s7=some s8
  h9 : run (model rest) (candidateStage9 256).surfaceBody s8=some s9
  h10 : run (model rest) (candidateStage10 256).surfaceBody s9=some s10
  h11 : run (model rest) (candidateStage11 256).surfaceBody s10=some s11
  h12 : run (model rest) (candidateStage12 256).surfaceBody s11=some s12
  h13 : run (model rest) (candidateStage13 256).surfaceBody s12=some s13
  h14 : run (model rest) (candidateStage14 256).surfaceBody s13=some s14
  h15 : run (model rest) (candidateStage15 256).surfaceBody s14=some s15
  h16 : run (model rest) (candidateStage16 256).surfaceBody s15=some s16

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidateStage0Exec rest 256 initial
  obtain ⟨s1,h1⟩ := candidateStage1Exec rest 256 s0
  obtain ⟨s2,h2⟩ := candidateStage2Exec rest 262144 s1
  obtain ⟨s3,h3⟩ := candidateStage3Exec rest 256 s2
  obtain ⟨s4,h4⟩ := candidateStage4Exec rest 256 s3
  obtain ⟨s5,h5⟩ := candidateStage5Exec rest 256 s4
  obtain ⟨s6,h6⟩ := candidateStage6Exec rest 262144 s5
  obtain ⟨s7,h7⟩ := candidateStage7Exec rest 262144 s6
  obtain ⟨s8,h8⟩ := candidateStage8Exec rest 256 s7
  obtain ⟨s9,h9⟩ := candidateStage9Exec rest 256 s8
  obtain ⟨s10,h10⟩ := candidateStage10Exec rest 256 s9
  obtain ⟨s11,h11⟩ := candidateStage11Exec rest 256 s10
  obtain ⟨s12,h12⟩ := candidateStage12Exec rest 256 s11
  obtain ⟨s13,h13⟩ := candidateStage13Exec rest 256 s12
  obtain ⟨s14,h14⟩ := candidateStage14Exec rest 256 s13
  obtain ⟨s15,h15⟩ := candidateStage15Exec rest 256 s14
  obtain ⟨s16,h16⟩ := candidateStage16Exec rest 256 s15
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩

theorem candidate_run (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial) :
    run (model rest)
      VeriTile.Bench.PretrainKernels.local_cross_entropy_ignore_fwd.Kernels.candidate.surfaceBody initial =
      some trace.s16 := by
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
  exact trace.h16

theorem candidate_frame_0 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vge" ∨ 256≤off) :
    trace.s0.mem reg off=initial.mem reg off := by
  exact candidateStage0_frame_run rest 256 initial trace.s0 trace.h0 reg off out

theorem candidate_frame_1 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vwhere" ∨ 256≤off) :
    trace.s1.mem reg off=trace.s0.mem reg off := by
  exact candidateStage1_frame_run rest 256 trace.s0 trace.s1 trace.h1 reg off out

theorem candidate_frame_2 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vto_copy" ∨ 262144≤off) :
    trace.s2.mem reg off=trace.s1.mem reg off := by
  exact candidateStage2_frame_run rest 262144 trace.s1 trace.s2 trace.h2 reg off out

theorem candidate_frame_3 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vne" ∨ 256≤off) :
    trace.s3.mem reg off=trace.s2.mem reg off := by
  exact candidateStage3_frame_run rest 256 trace.s2 trace.s3 trace.h3 reg off out

theorem candidate_frame_4 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vmax_1_value" ∨ 256≤off) :
    trace.s4.mem reg off=trace.s3.mem reg off := by
  exact candidateStage4_frame_run rest 256 trace.s3 trace.s4 trace.h4 reg off out

theorem candidate_frame_5 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vmax_1_index" ∨ 256≤off) :
    trace.s5.mem reg off=trace.s4.mem reg off := by
  exact candidateStage5_frame_run rest 256 trace.s4 trace.s5 trace.h5 reg off out

theorem candidate_frame_6 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub" ∨ 262144≤off) :
    trace.s6.mem reg off=trace.s5.mem reg off := by
  exact candidateStage6_frame_run rest 262144 trace.s5 trace.s6 trace.h6 reg off out

theorem candidate_frame_7 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vexp" ∨ 262144≤off) :
    trace.s7.mem reg off=trace.s6.mem reg off := by
  exact candidateStage7_frame_run rest 262144 trace.s6 trace.s7 trace.h7 reg off out

theorem candidate_frame_8 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsum_1" ∨ 256≤off) :
    trace.s8.mem reg off=trace.s7.mem reg off := by
  exact candidateStage8_frame_run rest 256 trace.s7 trace.s8 trace.h8 reg off out

theorem candidate_frame_9 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vclamp_min" ∨ 256≤off) :
    trace.s9.mem reg off=trace.s8.mem reg off := by
  exact candidateStage9_frame_run rest 256 trace.s8 trace.s9 trace.h9 reg off out

theorem candidate_frame_10 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vgather" ∨ 256≤off) :
    trace.s10.mem reg off=trace.s9.mem reg off := by
  exact candidateStage10_frame_run rest 256 trace.s9 trace.s10 trace.h10 reg off out

theorem candidate_frame_11 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub_1" ∨ 256≤off) :
    trace.s11.mem reg off=trace.s10.mem reg off := by
  exact candidateStage11_frame_run rest 256 trace.s10 trace.s11 trace.h11 reg off out

theorem candidate_frame_12 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vlog" ∨ 256≤off) :
    trace.s12.mem reg off=trace.s11.mem reg off := by
  exact candidateStage12_frame_run rest 256 trace.s11 trace.s12 trace.h12 reg off out

theorem candidate_frame_13 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vsub_2" ∨ 256≤off) :
    trace.s13.mem reg off=trace.s12.mem reg off := by
  exact candidateStage13_frame_run rest 256 trace.s12 trace.s13 trace.h13 reg off out

theorem candidate_frame_14 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vneg" ∨ 256≤off) :
    trace.s14.mem reg off=trace.s13.mem reg off := by
  exact candidateStage14_frame_run rest 256 trace.s13 trace.s14 trace.h14 reg off out

theorem candidate_frame_15 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"candidate_vwhere_2" ∨ 256≤off) :
    trace.s15.mem reg off=trace.s14.mem reg off := by
  exact candidateStage15_frame_run rest 256 trace.s14 trace.s15 trace.h15 reg off out

theorem candidate_frame_16 (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat) (out : reg≠"out" ∨ 256≤off) :
    trace.s16.mem reg off=trace.s15.mem reg off := by
  exact candidateStage16_frame_run rest 256 trace.s15 trace.s16 trace.h16 reg off out


theorem candidate_frame (rest : Algebra Carrier) (initial : State Carrier) (trace : CandidateTrace rest initial)
    (reg : RegionName) (off : Nat)
    (h0 : reg≠"candidate_vge" ∨ 256≤off)
    (h1 : reg≠"candidate_vwhere" ∨ 256≤off)
    (h2 : reg≠"candidate_vto_copy" ∨ 262144≤off)
    (h3 : reg≠"candidate_vne" ∨ 256≤off)
    (h4 : reg≠"candidate_vmax_1_value" ∨ 256≤off)
    (h5 : reg≠"candidate_vmax_1_index" ∨ 256≤off)
    (h6 : reg≠"candidate_vsub" ∨ 262144≤off)
    (h7 : reg≠"candidate_vexp" ∨ 262144≤off)
    (h8 : reg≠"candidate_vsum_1" ∨ 256≤off)
    (h9 : reg≠"candidate_vclamp_min" ∨ 256≤off)
    (h10 : reg≠"candidate_vgather" ∨ 256≤off)
    (h11 : reg≠"candidate_vsub_1" ∨ 256≤off)
    (h12 : reg≠"candidate_vlog" ∨ 256≤off)
    (h13 : reg≠"candidate_vsub_2" ∨ 256≤off)
    (h14 : reg≠"candidate_vneg" ∨ 256≤off)
    (h15 : reg≠"candidate_vwhere_2" ∨ 256≤off)
    (h16 : reg≠"out" ∨ 256≤off)
    : trace.s16.mem reg off=initial.mem reg off := by
  rw [candidate_frame_16 rest initial trace reg off h16,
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
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
