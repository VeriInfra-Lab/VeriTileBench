import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Agreement
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Gather
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Trace
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.LabelTrace

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

theorem agree_runs_3 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage3 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage2 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "input0" i.val=b.mem "input0" i.val)
    (i : Fin span) : aDone.mem "vto_copy" i.val=bDone.mem "candidate_vto_copy" i.val := by
  let old := originalStage3Exec rest span a
  let revised := candidateStage2Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vto_copy" i.val) oldMatch.symm).trans
    ((agree_3 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vto_copy" i.val) revisedMatch))

theorem agree_runs_4 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage4 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage4 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (i : Fin span) : aDone.mem "vmax_1_value" i.val=bDone.mem "candidate_vmax_1_value" i.val := by
  let old := originalStage4Exec rest span a
  let revised := candidateStage4Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vmax_1_value" i.val) oldMatch.symm).trans
    ((agree_4 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vmax_1_value" i.val) revisedMatch))

theorem agree_runs_6 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage6 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage6 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val)
    (i : Fin span) : aDone.mem "vsub" i.val=bDone.mem "candidate_vsub" i.val := by
  let old := originalStage6Exec rest span a
  let revised := candidateStage6Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub" i.val) oldMatch.symm).trans
    ((agree_6 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub" i.val) revisedMatch))

theorem agree_runs_7 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage7 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage7 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vsub" i.val=b.mem "candidate_vsub" i.val)
    (i : Fin span) : aDone.mem "vexp" i.val=bDone.mem "candidate_vexp" i.val := by
  let old := originalStage7Exec rest span a
  let revised := candidateStage7Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vexp" i.val) oldMatch.symm).trans
    ((agree_7 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vexp" i.val) revisedMatch))

theorem agree_runs_8 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage8 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage8 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vexp" i.val=b.mem "candidate_vexp" i.val)
    (i : Fin span) : aDone.mem "vsum_1" i.val=bDone.mem "candidate_vsum_1" i.val := by
  let old := originalStage8Exec rest span a
  let revised := candidateStage8Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsum_1" i.val) oldMatch.symm).trans
    ((agree_8 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsum_1" i.val) revisedMatch))

theorem agree_runs_9 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage9 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage12 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsum_1" i.val=b.mem "candidate_vsum_1" i.val)
    (i : Fin span) : aDone.mem "vlog" i.val=bDone.mem "candidate_vlog" i.val := by
  let old := originalStage9Exec rest span a
  let revised := candidateStage12Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vlog" i.val) oldMatch.symm).trans
    ((agree_9 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vlog" i.val) revisedMatch))

theorem agree_runs_10 (rest : Algebra Carrier)  (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage10 256).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage10 256).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vwhere_1" i.val=b.mem "candidate_vclamp_min" i.val)
    (admitted : ∀ i : Fin 256, 0≤(a.mem "vwhere_1" i.val).read .int ∧
      (a.mem "vwhere_1" i.val).read .int<1024)
    (i : Fin 256) : aDone.mem "vgather" i.val=bDone.mem "candidate_vgather" i.val := by
  let old := originalStage10Exec rest 256 a
  let revised := candidateStage10Exec rest 256 b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vgather" i.val) oldMatch.symm).trans
    ((agree_gather rest a b m0 m1 admitted i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vgather" i.val) revisedMatch))

theorem agree_runs_11 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage11 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage11 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vgather" i.val=b.mem "candidate_vgather" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val)
    (i : Fin span) : aDone.mem "vsub_1" i.val=bDone.mem "candidate_vsub_1" i.val := by
  let old := originalStage11Exec rest span a
  let revised := candidateStage11Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub_1" i.val) oldMatch.symm).trans
    ((agree_11 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub_1" i.val) revisedMatch))

theorem agree_runs_12 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage12 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage13 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsub_1" i.val=b.mem "candidate_vsub_1" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vlog" i.val=b.mem "candidate_vlog" i.val)
    (i : Fin span) : aDone.mem "vsub_2" i.val=bDone.mem "candidate_vsub_2" i.val := by
  let old := originalStage12Exec rest span a
  let revised := candidateStage13Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub_2" i.val) oldMatch.symm).trans
    ((agree_12 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub_2" i.val) revisedMatch))

theorem agree_runs_13 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage13 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage14 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsub_2" i.val=b.mem "candidate_vsub_2" i.val)
    (i : Fin span) : aDone.mem "vneg" i.val=bDone.mem "candidate_vneg" i.val := by
  let old := originalStage13Exec rest span a
  let revised := candidateStage14Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vneg" i.val) oldMatch.symm).trans
    ((agree_13 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vneg" i.val) revisedMatch))

theorem agree_runs_14 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage14 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage15 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vge" i.val=b.mem "candidate_vne" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vneg" i.val=b.mem "candidate_vneg" i.val)
    (i : Fin span) : aDone.mem "vwhere_2" i.val=bDone.mem "candidate_vwhere_2" i.val := by
  let old := originalStage14Exec rest span a
  let revised := candidateStage15Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vwhere_2" i.val) oldMatch.symm).trans
    ((agree_14 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vwhere_2" i.val) revisedMatch))

theorem agree_runs_15 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage15 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage16 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vwhere_2" i.val=b.mem "candidate_vwhere_2" i.val)
    (i : Fin span) : aDone.mem "out" i.val=bDone.mem "out" i.val := by
  let old := originalStage15Exec rest span a
  let revised := candidateStage16Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "out" i.val) oldMatch.symm).trans
    ((agree_15 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "out" i.val) revisedMatch))

theorem trace_equal (rest : Algebra Carrier) (initial : State Carrier)
    (orig : OriginalTrace rest initial) (cand : CandidateTrace rest initial)
    (labels : Fin 256 → Int) (labelCells : ∀ i, initial.mem "parameter0" i.val=Cell.mk .int (labels i))
    (validLabels : ∀ i, 0≤labels i ∧ labels i<1024) (i : Fin 256) :
    orig.s15.mem "out" i.val=cand.s16.mem "out" i.val := by
  have activeEqual (j : Fin 256) : orig.s0.mem "vge" j.val=cand.s0.mem "candidate_vge" j.val := by
    let oldExecuted := originalStage0Exec rest 256 initial
    let newExecuted := candidateStage0Exec rest 256 initial
    have oldEq : oldExecuted.val=orig.s0 := Option.some.inj (oldExecuted.property.symm.trans orig.h0)
    have newEq : newExecuted.val=cand.s0 := Option.some.inj (newExecuted.property.symm.trans cand.h0)
    rw [←oldEq,←newEq]
    exact agree_0 rest 256 (by decide) initial initial (fun _=>rfl) j
  have activeTyped (j : Fin 256) : orig.s0.mem "vge" j.val=
      Cell.mk .bool ((orig.s0.mem "vge" j.val).read .bool) := by
    let executed := originalStage0Exec rest 256 initial
    have same : executed.val=orig.s0 := Option.some.inj (executed.property.symm.trans orig.h0)
    exact same ▸ original_active_typed rest initial j
  have labelEqual (j : Fin 256) : orig.s9.mem "vwhere_1" j.val=cand.s9.mem "candidate_vclamp_min" j.val := by
    rw [original_gather_cells rest initial orig labels labelCells j,
      candidate_gather_cells rest initial cand labels labelCells (fun k=>(validLabels k).1) j,
      activeEqual j]
  have gatherValid (j : Fin 256) : 0≤(orig.s9.mem "vwhere_1" j.val).read .int ∧
      (orig.s9.mem "vwhere_1" j.val).read .int<1024 := by
    rw [original_gather_cells rest initial orig labels labelCells j]
    exact safeTarget_bounds _ _ (validLabels j)
  have loads_3_0 : ∀ j : Fin 262144, (orig.s2).mem "input0" j.val =
      (cand.s1).mem "input0" j.val := by
    intro j
    rw [original_frame_2 rest initial orig "input0" j.val (Or.inl (by decide)),
      original_frame_1 rest initial orig "input0" j.val (Or.inl (by decide)),
      original_frame_0 rest initial orig "input0" j.val (Or.inl (by decide))]
    rw [candidate_frame_1 rest initial cand "input0" j.val (Or.inl (by decide)),
      candidate_frame_0 rest initial cand "input0" j.val (Or.inl (by decide))]
  have result_3 : ∀ j : Fin 262144, orig.s3.mem "vto_copy" j.val =
      cand.s2.mem "candidate_vto_copy" j.val := by
    intro j
    exact agree_runs_3 rest 262144 (by decide) orig.s2 cand.s1
      orig.s3 cand.s2 orig.h3 cand.h2 loads_3_0 j
  have loads_4_0 : ∀ j : Fin 262144, (orig.s3).mem "vto_copy" j.val =
      (cand.s3).mem "candidate_vto_copy" j.val := by
    intro j
    rw [candidate_frame_3 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_3 j
  have result_4 : ∀ j : Fin 256, orig.s4.mem "vmax_1_value" j.val =
      cand.s4.mem "candidate_vmax_1_value" j.val := by
    intro j
    exact agree_runs_4 rest 256 (by decide) orig.s3 cand.s3
      orig.s4 cand.s4 orig.h4 cand.h4 loads_4_0 j
  have loads_6_0 : ∀ j : Fin 262144, (orig.s5).mem "vto_copy" j.val =
      (cand.s5).mem "candidate_vto_copy" j.val := by
    intro j
    rw [original_frame_5 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vto_copy" j.val (Or.inl (by decide))]
    rw [candidate_frame_5 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_3 j
  have loads_6_1 : ∀ j : Fin 256, (orig.s5).mem "vmax_1_value" j.val =
      (cand.s5).mem "candidate_vmax_1_value" j.val := by
    intro j
    rw [original_frame_5 rest initial orig "vmax_1_value" j.val (Or.inl (by decide))]
    rw [candidate_frame_5 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact result_4 j
  have result_6 : ∀ j : Fin 262144, orig.s6.mem "vsub" j.val =
      cand.s6.mem "candidate_vsub" j.val := by
    intro j
    exact agree_runs_6 rest 262144 (by decide) orig.s5 cand.s5
      orig.s6 cand.s6 orig.h6 cand.h6 loads_6_0 loads_6_1 j
  have loads_7_0 : ∀ j : Fin 262144, (orig.s6).mem "vsub" j.val =
      (cand.s6).mem "candidate_vsub" j.val := by
    intro j
    exact result_6 j
  have result_7 : ∀ j : Fin 262144, orig.s7.mem "vexp" j.val =
      cand.s7.mem "candidate_vexp" j.val := by
    intro j
    exact agree_runs_7 rest 262144 (by decide) orig.s6 cand.s6
      orig.s7 cand.s7 orig.h7 cand.h7 loads_7_0 j
  have loads_8_0 : ∀ j : Fin 262144, (orig.s7).mem "vexp" j.val =
      (cand.s7).mem "candidate_vexp" j.val := by
    intro j
    exact result_7 j
  have result_8 : ∀ j : Fin 256, orig.s8.mem "vsum_1" j.val =
      cand.s8.mem "candidate_vsum_1" j.val := by
    intro j
    exact agree_runs_8 rest 256 (by decide) orig.s7 cand.s7
      orig.s8 cand.s8 orig.h8 cand.h8 loads_8_0 j
  have loads_9_0 : ∀ j : Fin 256, (orig.s8).mem "vsum_1" j.val =
      (cand.s11).mem "candidate_vsum_1" j.val := by
    intro j
    rw [candidate_frame_11 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_10 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_9 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide))]
    exact result_8 j
  have result_9 : ∀ j : Fin 256, orig.s9.mem "vlog" j.val =
      cand.s12.mem "candidate_vlog" j.val := by
    intro j
    exact agree_runs_9 rest 256 (by decide) orig.s8 cand.s11
      orig.s9 cand.s12 orig.h9 cand.h12 loads_9_0 j
  have loads_10_0 : ∀ j : Fin 262144, (orig.s9).mem "vto_copy" j.val =
      (cand.s9).mem "candidate_vto_copy" j.val := by
    intro j
    rw [original_frame_9 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_8 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_7 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_6 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vto_copy" j.val (Or.inl (by decide))]
    rw [candidate_frame_9 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_8 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_3 j
  have loads_10_1 : ∀ j : Fin 256, (orig.s9).mem "vwhere_1" j.val =
      (cand.s9).mem "candidate_vclamp_min" j.val := by
    intro j
    exact labelEqual j
  have result_10 : ∀ j : Fin 256, orig.s10.mem "vgather" j.val =
      cand.s10.mem "candidate_vgather" j.val := by
    intro j
    exact agree_runs_10 rest orig.s9 cand.s9
      orig.s10 cand.s10 orig.h10 cand.h10 loads_10_0 loads_10_1 gatherValid j
  have loads_11_0 : ∀ j : Fin 256, (orig.s10).mem "vgather" j.val =
      (cand.s10).mem "candidate_vgather" j.val := by
    intro j
    exact result_10 j
  have loads_11_1 : ∀ j : Fin 256, (orig.s10).mem "vmax_1_value" j.val =
      (cand.s10).mem "candidate_vmax_1_value" j.val := by
    intro j
    rw [original_frame_10 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_9 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_8 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_7 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_6 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vmax_1_value" j.val (Or.inl (by decide))]
    rw [candidate_frame_10 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_9 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_8 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact result_4 j
  have result_11 : ∀ j : Fin 256, orig.s11.mem "vsub_1" j.val =
      cand.s11.mem "candidate_vsub_1" j.val := by
    intro j
    exact agree_runs_11 rest 256 (by decide) orig.s10 cand.s10
      orig.s11 cand.s11 orig.h11 cand.h11 loads_11_0 loads_11_1 j
  have loads_12_0 : ∀ j : Fin 256, (orig.s11).mem "vsub_1" j.val =
      (cand.s12).mem "candidate_vsub_1" j.val := by
    intro j
    rw [candidate_frame_12 rest initial cand "candidate_vsub_1" j.val (Or.inl (by decide))]
    exact result_11 j
  have loads_12_1 : ∀ j : Fin 256, (orig.s11).mem "vlog" j.val =
      (cand.s12).mem "candidate_vlog" j.val := by
    intro j
    rw [original_frame_11 rest initial orig "vlog" j.val (Or.inl (by decide)),
      original_frame_10 rest initial orig "vlog" j.val (Or.inl (by decide))]
    exact result_9 j
  have result_12 : ∀ j : Fin 256, orig.s12.mem "vsub_2" j.val =
      cand.s13.mem "candidate_vsub_2" j.val := by
    intro j
    exact agree_runs_12 rest 256 (by decide) orig.s11 cand.s12
      orig.s12 cand.s13 orig.h12 cand.h13 loads_12_0 loads_12_1 j
  have loads_13_0 : ∀ j : Fin 256, (orig.s12).mem "vsub_2" j.val =
      (cand.s13).mem "candidate_vsub_2" j.val := by
    intro j
    exact result_12 j
  have result_13 : ∀ j : Fin 256, orig.s13.mem "vneg" j.val =
      cand.s14.mem "candidate_vneg" j.val := by
    intro j
    exact agree_runs_13 rest 256 (by decide) orig.s12 cand.s13
      orig.s13 cand.s14 orig.h13 cand.h14 loads_13_0 j
  have loads_14_0 : ∀ j : Fin 256, (orig.s13).mem "vge" j.val =
      (cand.s14).mem "candidate_vne" j.val := by
    intro j
    rw [original_frame_13 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_12 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_11 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_10 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_9 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_8 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_7 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_6 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_3 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_2 rest initial orig "vge" j.val (Or.inl (by decide)),
      original_frame_1 rest initial orig "vge" j.val (Or.inl (by decide))]
    rw [candidate_selected_cells rest initial cand labels labelCells (fun k=>(validLabels k).1) j,
      ←activeEqual j]
    exact activeTyped j
  have loads_14_1 : ∀ j : Fin 256, (orig.s13).mem "vneg" j.val =
      (cand.s14).mem "candidate_vneg" j.val := by
    intro j
    exact result_13 j
  have result_14 : ∀ j : Fin 256, orig.s14.mem "vwhere_2" j.val =
      cand.s15.mem "candidate_vwhere_2" j.val := by
    intro j
    exact agree_runs_14 rest 256 (by decide) orig.s13 cand.s14
      orig.s14 cand.s15 orig.h14 cand.h15 loads_14_0 loads_14_1 j
  have loads_15_0 : ∀ j : Fin 256, (orig.s14).mem "vwhere_2" j.val =
      (cand.s15).mem "candidate_vwhere_2" j.val := by
    intro j
    exact result_14 j
  have result_15 : ∀ j : Fin 256, orig.s15.mem "out" j.val =
      cand.s16.mem "out" j.val := by
    intro j
    exact agree_runs_15 rest 256 (by decide) orig.s14 cand.s15
      orig.s15 cand.s16 orig.h15 cand.h16 loads_15_0 j
  exact result_15 i

#axiomsClean trace_equal
end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
