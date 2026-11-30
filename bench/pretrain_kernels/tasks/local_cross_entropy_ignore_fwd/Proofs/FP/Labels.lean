import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.OriginalExec
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_fwd.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnore
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier)
noncomputable section
set_option maxRecDepth 13000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def rowIndex (off : Nat) := off/2%128*2+off%2

theorem row_index (j : Fin 256) : rowIndex j.val=j.val := by
  unfold rowIndex
  have h := j.isLt
  omega

def targetWithSentinel (valid : Bool) (label : Int) : Int :=
  if valid then label else -100

def safeTarget (valid : Bool) (label : Int) : Int :=
  if valid then label else 0

theorem safeTarget_bounds (valid : Bool) (label : Int) (h : 0≤label ∧ label<1024) :
    0≤safeTarget valid label ∧ safeTarget valid label<1024 := by
  cases valid <;> simp [safeTarget,h.1,h.2]

theorem original_target_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (label : Int) (known : s.mem "parameter0" i.val=Cell.mk .int label) :
    (originalStage1Exec rest 256 s).val.mem "vwhere" i.val =
      Cell.mk .int (targetWithSentinel ((s.mem "vge" i.val).read .bool) label) := by
  simp only [originalStage1Exec]
  rw [dense_at 256 "vwhere" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [path, known]
  rfl

theorem candidate_target_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (label : Int) (known : s.mem "parameter0" i.val=Cell.mk .int label) :
    (candidateStage1Exec rest 256 s).val.mem "candidate_vwhere" i.val =
      Cell.mk .int (targetWithSentinel ((s.mem "candidate_vge" i.val).read .bool) label) := by
  simp only [candidateStage1Exec]
  rw [dense_at 256 "candidate_vwhere" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [path, known]
  rfl

theorem original_active_typed (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) :
    (originalStage0Exec rest 256 s).val.mem "vge" i.val =
      Cell.mk .bool (((originalStage0Exec rest 256 s).val.mem "vge" i.val).read .bool) := by
  simp only [originalStage0Exec]
  rw [dense_at 256 "vge" _ _ i.val i.isLt]
  rfl

theorem original_gather_target_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (label : Int) (known : s.mem "vwhere" i.val =
      Cell.mk .int (targetWithSentinel ((s.mem "vge" i.val).read .bool) label)) :
    (originalStage2Exec rest 256 s).val.mem "vwhere_1" i.val =
      Cell.mk .int (safeTarget ((s.mem "vge" i.val).read .bool) label) := by
  simp only [originalStage2Exec]
  rw [dense_at 256 "vwhere_1" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  simp only [path, known]
  cases valid : (s.mem "vge" i.val).read .bool <;>
    simp [valid, safeTarget, targetWithSentinel, Cell.read]

theorem candidate_clamp_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (valid : Bool) (label : Int) (nonnegative : 0≤label)
    (known : s.mem "candidate_vwhere" i.val=Cell.mk .int (targetWithSentinel valid label)) :
    (candidateStage9Exec rest 256 s).val.mem "candidate_vclamp_min" i.val =
      Cell.mk .int (safeTarget valid label) := by
  simp only [candidateStage9Exec]
  rw [dense_at 256 "candidate_vclamp_min" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  rw [path, known]
  cases valid
  · simp [safeTarget, targetWithSentinel, Cell.read]
  · by_cases positive : 0<label
    · simp [safeTarget, targetWithSentinel, Cell.read, positive]
    · have zero : label=0 := by omega
      simp [safeTarget, targetWithSentinel, Cell.read, zero]

theorem candidate_selected_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (valid : Bool) (label : Int) (nonnegative : 0≤label)
    (known : s.mem "candidate_vwhere" i.val=Cell.mk .int (targetWithSentinel valid label)) :
    (candidateStage3Exec rest 256 s).val.mem "candidate_vne" i.val=Cell.mk .bool valid := by
  simp only [candidateStage3Exec]
  rw [dense_at 256 "candidate_vne" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  rw [path, known]
  have distinct : label≠-100 := by omega
  cases valid <;> simp [targetWithSentinel,Cell.read,distinct]

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnore
