import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Labels
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.Trace

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem original_target_cells (rest : Algebra Carrier) (initial : State Carrier)
    (orig : OriginalTrace rest initial) (labels : Fin 256 → Int)
    (input : ∀ j, initial.mem "parameter0" j.val=Cell.mk .int (labels j)) (j : Fin 256) :
    orig.s1.mem "vwhere" j.val=Cell.mk .int
      (targetWithSentinel ((orig.s0.mem "vge" j.val).read .bool) (labels j)) := by
  have label : orig.s0.mem "parameter0" j.val=Cell.mk .int (labels j) := by
    rw [original_frame_0 rest initial orig "parameter0" j.val (Or.inl (by decide))]
    exact input j
  let executed := originalStage1Exec rest 256 orig.s0
  have frame : executed.val=orig.s1 := Option.some.inj (executed.property.symm.trans orig.h1)
  exact (congrArg (fun s : State Carrier => s.mem "vwhere" j.val) frame.symm).trans
    (original_target_at rest orig.s0 j (labels j) label)

theorem candidate_target_cells (rest : Algebra Carrier) (initial : State Carrier)
    (cand : CandidateTrace rest initial) (labels : Fin 256 → Int)
    (input : ∀ j, initial.mem "parameter0" j.val=Cell.mk .int (labels j)) (j : Fin 256) :
    cand.s1.mem "candidate_vwhere" j.val=Cell.mk .int
      (targetWithSentinel ((cand.s0.mem "candidate_vge" j.val).read .bool) (labels j)) := by
  have label : cand.s0.mem "parameter0" j.val=Cell.mk .int (labels j) := by
    rw [candidate_frame_0 rest initial cand "parameter0" j.val (Or.inl (by decide))]
    exact input j
  let executed := candidateStage1Exec rest 256 cand.s0
  have frame : executed.val=cand.s1 := Option.some.inj (executed.property.symm.trans cand.h1)
  exact (congrArg (fun s : State Carrier => s.mem "candidate_vwhere" j.val) frame.symm).trans
    (candidate_target_at rest cand.s0 j (labels j) label)

theorem original_gather_cells (rest : Algebra Carrier) (initial : State Carrier)
    (orig : OriginalTrace rest initial) (labels : Fin 256 → Int)
    (input : ∀ j, initial.mem "parameter0" j.val=Cell.mk .int (labels j)) (j : Fin 256) :
    orig.s9.mem "vwhere_1" j.val=Cell.mk .int
      (safeTarget ((orig.s0.mem "vge" j.val).read .bool) (labels j)) := by
  rw [original_frame_9 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_8 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_7 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_6 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_5 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_4 rest initial orig "vwhere_1" j.val (Or.inl (by decide)),
      original_frame_3 rest initial orig "vwhere_1" j.val (Or.inl (by decide))]
  have known : orig.s1.mem "vwhere" j.val=Cell.mk .int
      (targetWithSentinel ((orig.s1.mem "vge" j.val).read .bool) (labels j)) := by
    rw [original_frame_1 rest initial orig "vge" j.val (Or.inl (by decide))]
    exact original_target_cells rest initial orig labels input j
  have active : orig.s1.mem "vge" j.val=orig.s0.mem "vge" j.val :=
    original_frame_1 rest initial orig "vge" j.val (Or.inl (by decide))
  rw [←active]
  let executed := originalStage2Exec rest 256 orig.s1
  have frame : executed.val=orig.s2 := Option.some.inj (executed.property.symm.trans orig.h2)
  exact (congrArg (fun s : State Carrier => s.mem "vwhere_1" j.val) frame.symm).trans
    (original_gather_target_at rest orig.s1 j (labels j) known)

theorem candidate_gather_cells (rest : Algebra Carrier) (initial : State Carrier)
    (cand : CandidateTrace rest initial) (labels : Fin 256 → Int)
    (input : ∀ j, initial.mem "parameter0" j.val=Cell.mk .int (labels j))
    (lower : ∀ j, 0≤labels j) (j : Fin 256) :
    cand.s9.mem "candidate_vclamp_min" j.val=Cell.mk .int
      (safeTarget ((cand.s0.mem "candidate_vge" j.val).read .bool) (labels j)) := by
  have known : cand.s8.mem "candidate_vwhere" j.val=Cell.mk .int
      (targetWithSentinel ((cand.s0.mem "candidate_vge" j.val).read .bool) (labels j)) := by
    rw [candidate_frame_8 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide)),
      candidate_frame_2 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide))]
    exact candidate_target_cells rest initial cand labels input j
  let executed := candidateStage9Exec rest 256 cand.s8
  have frame : executed.val=cand.s9 := Option.some.inj (executed.property.symm.trans cand.h9)
  exact (congrArg (fun s : State Carrier => s.mem "candidate_vclamp_min" j.val) frame.symm).trans
    (candidate_clamp_at rest cand.s8 j _ (labels j) (lower j) known)

theorem candidate_selected_cells (rest : Algebra Carrier) (initial : State Carrier)
    (cand : CandidateTrace rest initial) (labels : Fin 256 → Int)
    (input : ∀ j, initial.mem "parameter0" j.val=Cell.mk .int (labels j))
    (lower : ∀ j, 0≤labels j) (j : Fin 256) :
    cand.s14.mem "candidate_vne" j.val=Cell.mk .bool ((cand.s0.mem "candidate_vge" j.val).read .bool) := by
  rw [candidate_frame_14 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_13 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_12 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_11 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_10 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_9 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_8 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_7 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_6 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "candidate_vne" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "candidate_vne" j.val (Or.inl (by decide))]
  have known : cand.s2.mem "candidate_vwhere" j.val=Cell.mk .int
      (targetWithSentinel ((cand.s0.mem "candidate_vge" j.val).read .bool) (labels j)) := by
    rw [candidate_frame_2 rest initial cand "candidate_vwhere" j.val (Or.inl (by decide))]
    exact candidate_target_cells rest initial cand labels input j
  let executed := candidateStage3Exec rest 256 cand.s2
  have frame : executed.val=cand.s3 := Option.some.inj (executed.property.symm.trans cand.h3)
  exact (congrArg (fun s : State Carrier => s.mem "candidate_vne" j.val) frame.symm).trans
    (candidate_selected_at rest cand.s2 j _ (labels j) (lower j) known)

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
