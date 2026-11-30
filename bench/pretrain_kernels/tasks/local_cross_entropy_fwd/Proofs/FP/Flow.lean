import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Agreement
import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Gather
import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.LabelTrace

namespace VeriTile.Triton.FP.LocalCrossEntropy
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

theorem agree_runs_0 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage0 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage0 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "input0" i.val=b.mem "input0" i.val)
    (i : Fin span) : aDone.mem "vto_copy" i.val=bDone.mem "candidate_vto_copy" i.val := by
  let old := originalStage0Exec rest span a
  let revised := candidateStage0Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vto_copy" i.val) oldMatch.symm).trans
    ((agree_0 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vto_copy" i.val) revisedMatch))

theorem agree_runs_1 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage1 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage2 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (i : Fin span) : aDone.mem "vmax_1_value" i.val=bDone.mem "candidate_vmax_1_value" i.val := by
  let old := originalStage1Exec rest span a
  let revised := candidateStage2Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vmax_1_value" i.val) oldMatch.symm).trans
    ((agree_1 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vmax_1_value" i.val) revisedMatch))

theorem agree_runs_3 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage3 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage4 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val)
    (i : Fin span) : aDone.mem "vsub" i.val=bDone.mem "candidate_vsub" i.val := by
  let old := originalStage3Exec rest span a
  let revised := candidateStage4Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub" i.val) oldMatch.symm).trans
    ((agree_3 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub" i.val) revisedMatch))

theorem agree_runs_4 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤262144) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage4 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage5 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vsub" i.val=b.mem "candidate_vsub" i.val)
    (i : Fin span) : aDone.mem "vexp" i.val=bDone.mem "candidate_vexp" i.val := by
  let old := originalStage4Exec rest span a
  let revised := candidateStage5Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vexp" i.val) oldMatch.symm).trans
    ((agree_4 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vexp" i.val) revisedMatch))

theorem agree_runs_5 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage5 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage6 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vexp" i.val=b.mem "candidate_vexp" i.val)
    (i : Fin span) : aDone.mem "vsum_1" i.val=bDone.mem "candidate_vsum_1" i.val := by
  let old := originalStage5Exec rest span a
  let revised := candidateStage6Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsum_1" i.val) oldMatch.symm).trans
    ((agree_5 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsum_1" i.val) revisedMatch))

theorem agree_runs_6 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage6 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage10 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsum_1" i.val=b.mem "candidate_vsum_1" i.val)
    (i : Fin span) : aDone.mem "vlog" i.val=bDone.mem "candidate_vlog" i.val := by
  let old := originalStage6Exec rest span a
  let revised := candidateStage10Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vlog" i.val) oldMatch.symm).trans
    ((agree_6 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vlog" i.val) revisedMatch))

theorem agree_runs_7 (rest : Algebra Carrier)  (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage7 256).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage8 256).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 262144, a.mem "vto_copy" i.val=b.mem "candidate_vto_copy" i.val)
    (m1 : ∀ i : Fin 256, a.mem "parameter0" i.val=b.mem "candidate_vclamp_min" i.val)
    (admitted : ∀ i : Fin 256, 0≤(a.mem "parameter0" i.val).read .int ∧
      (a.mem "parameter0" i.val).read .int<1024)
    (i : Fin 256) : aDone.mem "vgather" i.val=bDone.mem "candidate_vgather" i.val := by
  let old := originalStage7Exec rest 256 a
  let revised := candidateStage8Exec rest 256 b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vgather" i.val) oldMatch.symm).trans
    ((agree_gather rest a b m0 m1 admitted i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vgather" i.val) revisedMatch))

theorem agree_runs_8 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage8 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage9 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vgather" i.val=b.mem "candidate_vgather" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vmax_1_value" i.val=b.mem "candidate_vmax_1_value" i.val)
    (i : Fin span) : aDone.mem "vsub_1" i.val=bDone.mem "candidate_vsub_1" i.val := by
  let old := originalStage8Exec rest span a
  let revised := candidateStage9Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub_1" i.val) oldMatch.symm).trans
    ((agree_8 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub_1" i.val) revisedMatch))

theorem agree_runs_9 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage9 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage11 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsub_1" i.val=b.mem "candidate_vsub_1" i.val)
    (m1 : ∀ i : Fin 256, a.mem "vlog" i.val=b.mem "candidate_vlog" i.val)
    (i : Fin span) : aDone.mem "vsub_2" i.val=bDone.mem "candidate_vsub_2" i.val := by
  let old := originalStage9Exec rest span a
  let revised := candidateStage11Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vsub_2" i.val) oldMatch.symm).trans
    ((agree_9 rest span safeSpan a b m0 m1 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vsub_2" i.val) revisedMatch))

theorem agree_runs_10 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage10 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage12 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vsub_2" i.val=b.mem "candidate_vsub_2" i.val)
    (i : Fin span) : aDone.mem "vneg" i.val=bDone.mem "candidate_vneg" i.val := by
  let old := originalStage10Exec rest span a
  let revised := candidateStage12Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "vneg" i.val) oldMatch.symm).trans
    ((agree_10 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "candidate_vneg" i.val) revisedMatch))

theorem agree_runs_11 (rest : Algebra Carrier) (span : Nat) (safeSpan : span≤256) (a b aDone bDone : State Carrier)
    (ranL : run (model rest) (originalStage11 span).surfaceBody a=some aDone)
    (ranR : run (model rest) (candidateStage14 span).surfaceBody b=some bDone)
    (m0 : ∀ i : Fin 256, a.mem "vneg" i.val=b.mem "candidate_vwhere" i.val)
    (i : Fin span) : aDone.mem "out" i.val=bDone.mem "out" i.val := by
  let old := originalStage11Exec rest span a
  let revised := candidateStage14Exec rest span b
  have oldMatch : old.val=aDone := Option.some.inj (old.property.symm.trans ranL)
  have revisedMatch : revised.val=bDone := Option.some.inj (revised.property.symm.trans ranR)
  exact (congrArg (fun s : State Carrier => s.mem "out" i.val) oldMatch.symm).trans
    ((agree_11 rest span safeSpan a b m0 i).trans
      (congrArg (fun s : State Carrier => s.mem "out" i.val) revisedMatch))

theorem candidate_negative_typed (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (candidateStage12Exec rest 256 s).val.mem "candidate_vneg" i.val =
      Cell.mk .real (((candidateStage12Exec rest 256 s).val.mem "candidate_vneg" i.val).read .real) := by
  simp only [candidateStage12Exec]
  rw [dense_at 256 "candidate_vneg" _ _ i.val i.isLt]
  rfl

theorem guarded_negation (rest : Algebra Carrier) (initial : State Carrier) (cand : CandidateTrace rest initial)
    (i : Fin 256) (live : cand.s12.mem "candidate_vne" i.val = Cell.mk .bool Bool.true) :
    cand.s13.mem "candidate_vwhere" i.val=cand.s12.mem "candidate_vneg" i.val := by
  let neg := candidateStage12Exec rest 256 cand.s11
  let out := candidateStage13Exec rest 256 cand.s12
  have negMatches : neg.val=cand.s12 := Option.some.inj (neg.property.symm.trans cand.h12)
  have outMatches : out.val=cand.s13 := Option.some.inj (out.property.symm.trans cand.h13)
  have typed : cand.s12.mem "candidate_vneg" i.val =
      Cell.mk .real ((cand.s12.mem "candidate_vneg" i.val).read .real) :=
    negMatches ▸ candidate_negative_typed rest cand.s11 i
  have chosen := guarded_at rest cand.s12 i live
  have cast : (model rest).fp32Load ((cand.s12.mem "candidate_vneg" i.val).read .real) =
      (cand.s12.mem "candidate_vneg" i.val).read .real := rfl
  rw [cast] at chosen
  exact (congrArg (fun state : State Carrier => state.mem "candidate_vwhere" i.val) outMatches.symm).trans
    (chosen.trans typed.symm)

theorem trace_equal (rest : Algebra Carrier) (initial : State Carrier)
    (orig : OriginalTrace rest initial) (cand : CandidateTrace rest initial)
    (labels : Fin 256 → Int) (labelCells : ∀ i, initial.mem "parameter0" i.val=Cell.mk .int (labels i))
    (validLabels : ∀ i, 0≤labels i ∧ labels i<1024) (i : Fin 256) :
    orig.s11.mem "out" i.val=cand.s14.mem "out" i.val := by
  have valid : ∀ j : Fin 256, cand.s12.mem "candidate_vne" j.val=Cell.mk .bool Bool.true := by
    intro j
    rw [candidate_frame_12 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_11 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_10 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_9 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_8 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_2 rest initial cand "candidate_vne" j.val (Or.inl (by decide))]
    let executed := candidateStage1Exec rest 256 cand.s0
    have same : executed.val=cand.s1 := Option.some.inj (executed.property.symm.trans cand.h1)
    have label : cand.s0.mem "parameter0" j.val=Cell.mk .int (labels j) := by
      rw [candidate_frame_0 rest initial cand "parameter0" j.val (Or.inl (by decide))]
      exact labelCells j
    exact (congrArg (fun state : State Carrier => state.mem "candidate_vne" j.val) same.symm).trans
      (valid_at rest cand.s0 j (labels j) label (validLabels j).1)
  have clamp := candidate_label_cells rest initial cand labels labelCells (fun j => (validLabels j).1)
  have originalLabels := original_label_cells rest initial orig labels labelCells
  have gatherValid : ∀ j : Fin 256, 0≤(orig.s6.mem "parameter0" j.val).read .int ∧
      (orig.s6.mem "parameter0" j.val).read .int<1024 := by
    intro j
    rw [originalLabels j]
    exact validLabels j
  have loads_0_0 : ∀ j : Fin 262144, (initial).mem "input0" j.val =
      (initial).mem "input0" j.val := by
    intro j
    rfl
  have result_0 : ∀ j : Fin 262144, orig.s0.mem "vto_copy" j.val =
      cand.s0.mem "candidate_vto_copy" j.val := by
    intro j
    exact agree_runs_0 rest 262144 (by decide) initial initial
      orig.s0 cand.s0 orig.h0 cand.h0 loads_0_0 j
  have loads_1_0 : ∀ j : Fin 262144, (orig.s0).mem "vto_copy" j.val =
      (cand.s1).mem "candidate_vto_copy" j.val := by
    intro j
    rw [candidate_frame_1 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_0 j
  have result_1 : ∀ j : Fin 256, orig.s1.mem "vmax_1_value" j.val =
      cand.s2.mem "candidate_vmax_1_value" j.val := by
    intro j
    exact agree_runs_1 rest 256 (by decide) orig.s0 cand.s1
      orig.s1 cand.s2 orig.h1 cand.h2 loads_1_0 j
  have loads_3_0 : ∀ j : Fin 262144, (orig.s2).mem "vto_copy" j.val =
      (cand.s3).mem "candidate_vto_copy" j.val := by
    intro j
    rw [original_frame_2 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_1 rest initial orig "vto_copy" j.val (Or.inl (by decide))]
    rw [candidate_frame_3 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_2 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_1 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_0 j
  have loads_3_1 : ∀ j : Fin 256, (orig.s2).mem "vmax_1_value" j.val =
      (cand.s3).mem "candidate_vmax_1_value" j.val := by
    intro j
    rw [original_frame_2 rest initial orig "vmax_1_value" j.val (Or.inl (by decide))]
    rw [candidate_frame_3 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact result_1 j
  have result_3 : ∀ j : Fin 262144, orig.s3.mem "vsub" j.val =
      cand.s4.mem "candidate_vsub" j.val := by
    intro j
    exact agree_runs_3 rest 262144 (by decide) orig.s2 cand.s3
      orig.s3 cand.s4 orig.h3 cand.h4 loads_3_0 loads_3_1 j
  have loads_4_0 : ∀ j : Fin 262144, (orig.s3).mem "vsub" j.val =
      (cand.s4).mem "candidate_vsub" j.val := by
    intro j
    exact result_3 j
  have result_4 : ∀ j : Fin 262144, orig.s4.mem "vexp" j.val =
      cand.s5.mem "candidate_vexp" j.val := by
    intro j
    exact agree_runs_4 rest 262144 (by decide) orig.s3 cand.s4
      orig.s4 cand.s5 orig.h4 cand.h5 loads_4_0 j
  have loads_5_0 : ∀ j : Fin 262144, (orig.s4).mem "vexp" j.val =
      (cand.s5).mem "candidate_vexp" j.val := by
    intro j
    exact result_4 j
  have result_5 : ∀ j : Fin 256, orig.s5.mem "vsum_1" j.val =
      cand.s6.mem "candidate_vsum_1" j.val := by
    intro j
    exact agree_runs_5 rest 256 (by decide) orig.s4 cand.s5
      orig.s5 cand.s6 orig.h5 cand.h6 loads_5_0 j
  have loads_6_0 : ∀ j : Fin 256, (orig.s5).mem "vsum_1" j.val =
      (cand.s9).mem "candidate_vsum_1" j.val := by
    intro j
    rw [candidate_frame_9 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_8 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vsum_1" j.val (Or.inl (by decide))]
    exact result_5 j
  have result_6 : ∀ j : Fin 256, orig.s6.mem "vlog" j.val =
      cand.s10.mem "candidate_vlog" j.val := by
    intro j
    exact agree_runs_6 rest 256 (by decide) orig.s5 cand.s9
      orig.s6 cand.s10 orig.h6 cand.h10 loads_6_0 j
  have loads_7_0 : ∀ j : Fin 262144, (orig.s6).mem "vto_copy" j.val =
      (cand.s7).mem "candidate_vto_copy" j.val := by
    intro j
    rw [original_frame_6 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_3 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_2 rest initial orig "vto_copy" j.val (Or.inl (by decide)),
      original_frame_1 rest initial orig "vto_copy" j.val (Or.inl (by decide))]
    rw [candidate_frame_7 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_2 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide)),
      candidate_frame_1 rest initial cand "candidate_vto_copy" j.val (Or.inl (by decide))]
    exact result_0 j
  have loads_7_1 : ∀ j : Fin 256, (orig.s6).mem "parameter0" j.val =
      (cand.s7).mem "candidate_vclamp_min" j.val := by
    intro j
    exact (originalLabels j).trans (clamp j).symm
  have result_7 : ∀ j : Fin 256, orig.s7.mem "vgather" j.val =
      cand.s8.mem "candidate_vgather" j.val := by
    intro j
    exact agree_runs_7 rest orig.s6 cand.s7
      orig.s7 cand.s8 orig.h7 cand.h8 loads_7_0 loads_7_1 gatherValid j
  have loads_8_0 : ∀ j : Fin 256, (orig.s7).mem "vgather" j.val =
      (cand.s8).mem "candidate_vgather" j.val := by
    intro j
    exact result_7 j
  have loads_8_1 : ∀ j : Fin 256, (orig.s7).mem "vmax_1_value" j.val =
      (cand.s8).mem "candidate_vmax_1_value" j.val := by
    intro j
    rw [original_frame_7 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_6 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_3 rest initial orig "vmax_1_value" j.val (Or.inl (by decide)),
      original_frame_2 rest initial orig "vmax_1_value" j.val (Or.inl (by decide))]
    rw [candidate_frame_8 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vmax_1_value" j.val (Or.inl (by decide))]
    exact result_1 j
  have result_8 : ∀ j : Fin 256, orig.s8.mem "vsub_1" j.val =
      cand.s9.mem "candidate_vsub_1" j.val := by
    intro j
    exact agree_runs_8 rest 256 (by decide) orig.s7 cand.s8
      orig.s8 cand.s9 orig.h8 cand.h9 loads_8_0 loads_8_1 j
  have loads_9_0 : ∀ j : Fin 256, (orig.s8).mem "vsub_1" j.val =
      (cand.s10).mem "candidate_vsub_1" j.val := by
    intro j
    rw [candidate_frame_10 rest initial cand "candidate_vsub_1" j.val (Or.inl (by decide))]
    exact result_8 j
  have loads_9_1 : ∀ j : Fin 256, (orig.s8).mem "vlog" j.val =
      (cand.s10).mem "candidate_vlog" j.val := by
    intro j
    rw [original_frame_8 rest initial orig "vlog" j.val (Or.inl (by decide)),
      original_frame_7 rest initial orig "vlog" j.val (Or.inl (by decide))]
    exact result_6 j
  have result_9 : ∀ j : Fin 256, orig.s9.mem "vsub_2" j.val =
      cand.s11.mem "candidate_vsub_2" j.val := by
    intro j
    exact agree_runs_9 rest 256 (by decide) orig.s8 cand.s10
      orig.s9 cand.s11 orig.h9 cand.h11 loads_9_0 loads_9_1 j
  have loads_10_0 : ∀ j : Fin 256, (orig.s9).mem "vsub_2" j.val =
      (cand.s11).mem "candidate_vsub_2" j.val := by
    intro j
    exact result_9 j
  have result_10 : ∀ j : Fin 256, orig.s10.mem "vneg" j.val =
      cand.s12.mem "candidate_vneg" j.val := by
    intro j
    exact agree_runs_10 rest 256 (by decide) orig.s9 cand.s11
      orig.s10 cand.s12 orig.h10 cand.h12 loads_10_0 j
  have loads_11_0 : ∀ j : Fin 256, (orig.s10).mem "vneg" j.val =
      (cand.s13).mem "candidate_vwhere" j.val := by
    intro j
    exact (result_10 j).trans (guarded_negation rest initial cand j (valid j)).symm
  have result_11 : ∀ j : Fin 256, orig.s11.mem "out" j.val =
      cand.s14.mem "out" j.val := by
    intro j
    exact agree_runs_11 rest 256 (by decide) orig.s10 cand.s13
      orig.s11 cand.s14 orig.h11 cand.h14 loads_11_0 j
  exact result_11 i

#axiomsClean trace_equal
end
end VeriTile.Triton.FP.LocalCrossEntropy
