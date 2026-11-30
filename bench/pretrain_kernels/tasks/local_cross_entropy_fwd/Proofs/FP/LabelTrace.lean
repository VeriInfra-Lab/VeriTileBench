import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Labels
import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.Trace

namespace VeriTile.Triton.FP.LocalCrossEntropy
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem original_label_cells (rest : Algebra Carrier) (initial : State Carrier) (orig : OriginalTrace rest initial)
    (labels : Fin 256 → Int) (labelCells : ∀ i, initial.mem "parameter0" i.val=Cell.mk .int (labels i))
    (j : Fin 256) : orig.s6.mem "parameter0" j.val=Cell.mk .int (labels j) := by
  rw [original_frame_6 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_5 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_4 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_3 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_2 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_1 rest initial orig "parameter0" j.val (Or.inl (by decide)),
    original_frame_0 rest initial orig "parameter0" j.val (Or.inl (by decide))]
  exact labelCells j

theorem candidate_label_cells (rest : Algebra Carrier) (initial : State Carrier) (cand : CandidateTrace rest initial)
    (labels : Fin 256 → Int) (labelCells : ∀ i, initial.mem "parameter0" i.val=Cell.mk .int (labels i))
    (lower : ∀ i, 0≤labels i) (j : Fin 256) :
    cand.s7.mem "candidate_vclamp_min" j.val=Cell.mk .int (labels j) := by
  let executed := candidateStage7Exec rest 256 cand.s6
  have same : executed.val=cand.s7 := Option.some.inj (executed.property.symm.trans cand.h7)
  have label : cand.s6.mem "parameter0" j.val=Cell.mk .int (labels j) := by
    rw [candidate_frame_6 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_5 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_4 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_3 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_2 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_1 rest initial cand "parameter0" j.val (Or.inl (by decide)),
      candidate_frame_0 rest initial cand "parameter0" j.val (Or.inl (by decide))]
    exact labelCells j
  exact (congrArg (fun state : State Carrier => state.mem "candidate_vclamp_min" j.val) same.symm).trans
    (clamped_at rest cand.s6 j (labels j) label (lower j))

#axiomsClean original_label_cells
#axiomsClean candidate_label_cells
end
end VeriTile.Triton.FP.LocalCrossEntropy
