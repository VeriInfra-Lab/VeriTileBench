import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairMatrix3_82
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal3Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate82Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21500000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pairMatrixResult3_82At (rest : Algebra Word) (rows localRows cols : Nat) (s t : State Word)
    (lhs : Corresponds s t "input0" "input0" (0) (320*64))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64))
    (i : Fin rows) (j : Fin localRows) (c : Fin cols)
    (fit : cols≤1024) (legal : j.val<96) (row : i.val=192+j.val) :
    (resultOriginal3At rest rows cols s).mem "vmm" (i.val*1024+c.val) =
      (resultCandidate82At rest localRows cols t).mem "candidate_vmm_10" (j.val*1024+c.val) := by
  let a := prepareOriginal3 rest rows cols s
  let b := prepareCandidate82 rest localRows cols t
  have retainA : a.val.mem=s.mem := by unfold a prepareOriginal3; rfl
  have retainB : b.val.mem=t.mem := by unfold b prepareCandidate82; rfl
  have lhs' : Corresponds a.val b.val "input0" "input0" (0) (320*64) := by
    intro x fit
    rw [retainA,retainB]
    exact lhs x fit
  have rhs' : Corresponds a.val b.val "vmul" "candidate_vmul" 0 (1024*64) := by
    intro x fit
    rw [retainA,retainB]
    exact rhs x fit
  exact matrixWords3_82 rest rows localRows cols a.val b.val
    (preparedOriginal3 rest rows cols s) (preparedCandidate82 rest localRows cols t)
    lhs' rhs' i j c fit legal row

attribute [local irreducible] resultOriginal3At resultCandidate82At in
theorem pairMatrixResult3_82 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s t a z : State Word)
    (seen : WriteStep (model rest) b original3.surfaceBody "vmm" 327680 s a)
    (other : z = resultCandidate82At rest 96 1024 t)
    (lhs : Corresponds s t "input0" "input0" (0) (320*64))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64)) :
    Corresponds a z "vmm" "candidate_vmm_10" (192*1024) (96*1024) := by
  have thisRun : a = resultOriginal3At rest 320 1024 s :=
    resultOfRun seen (matrixStepOriginal3 rest b fit s).trace.ran
  have rowsAgree (i : Fin 96) (j : Fin 1024) :
      a.mem "vmm" ((192+i.val)*1024+j.val) =
      z.mem "candidate_vmm_10" (i.val*1024+j.val) := by
    let global : Fin 320 := ⟨192+i.val, by have bound := i.isLt; omega⟩
    have firstEq := congrArg (fun x : State Word => x.mem "vmm" ((192+i.val)*1024+j.val)) thisRun
    have lastEq := congrArg (fun x : State Word => x.mem "candidate_vmm_10" (i.val*1024+j.val)) other
    have stepEq := pairMatrixResult3_82At rest 320 96 1024 s t lhs rhs global i j
      (Nat.le_refl _) i.isLt rfl
    exact firstEq.trans (stepEq.trans lastEq.symm)
  exact flatten_relation (by decide : 0<1024) a z "vmm" "candidate_vmm_10" rowsAgree (Nat.le_refl _)

#axiomsClean pairMatrixResult3_82
end
end VeriTile.Triton.FP.ChunkedLM.DX
