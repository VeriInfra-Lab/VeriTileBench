import bench.pretrain_kernels.tasks.local_cross_entropy_fwd.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropy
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

theorem valid_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) (label : Int)
    (known : s.mem "parameter0" i.val = Cell.mk .int label) (nonnegative : 0≤label) :
    (candidateStage1Exec rest 256 s).val.mem "candidate_vne" i.val = Cell.mk .bool Bool.true := by
  simp only [candidateStage1Exec]
  rw [dense_at 256 "candidate_vne" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  rw [path,known]
  have available : label≠-100 := by omega
  simp [Cell.read,available]

theorem clamped_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256) (label : Int)
    (known : s.mem "parameter0" i.val = Cell.mk .int label) (nonnegative : 0≤label) :
    (candidateStage7Exec rest 256 s).val.mem "candidate_vclamp_min" i.val = Cell.mk .int label := by
  simp only [candidateStage7Exec]
  rw [dense_at 256 "candidate_vclamp_min" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  rw [path,known]
  by_cases positive : 0<label
  · simp [Cell.read,positive]
  · have zero : label=0 := by omega
    simp [Cell.read,zero]

theorem guarded_at (rest : Algebra Carrier) (s : State Carrier) (i : Fin 256)
    (valid : s.mem "candidate_vne" i.val = Cell.mk .bool Bool.true) :
    (candidateStage13Exec rest 256 s).val.mem "candidate_vwhere" i.val =
      Cell.mk .real ((model rest).fp32Load ((s.mem "candidate_vneg" i.val).read .real)) := by
  simp only [candidateStage13Exec]
  rw [dense_at 256 "candidate_vwhere" _ _ i.val i.isLt]
  have path : i.val/2%128*2+i.val%2=i.val := row_index i
  have condition : (s.mem "candidate_vne" i.val).read .bool=Bool.true := by
    rw [valid]
    rfl
  simp only [path,if_pos condition,ofFloat,toFloat,id_eq] <;> rfl

#axiomsClean valid_at
#axiomsClean clamped_at
#axiomsClean guarded_at
end
end VeriTile.Triton.FP.LocalCrossEntropy
