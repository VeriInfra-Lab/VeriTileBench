import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairMatrix3_121
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal3Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate121Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21500000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pairMatrixResult3_121At (rest : Algebra Word) (rows localRows cols : Nat) (s t : State Word)
    (lhs : Corresponds s t "input0" "input0" (0) (320*64))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64))
    (i : Fin rows) (j : Fin localRows) (c : Fin cols)
    (fit : cols≤1024) (legal : j.val<32) (row : i.val=288+j.val) :
    (resultOriginal3At rest rows cols s).mem "vmm" (i.val*1024+c.val) =
      (resultCandidate121At rest localRows cols t).mem "candidate_vmm_13" (j.val*1024+c.val) := by
  let a := prepareOriginal3 rest rows cols s
  let b := prepareCandidate121 rest localRows cols t
  have retainA : a.val.mem=s.mem := by unfold a prepareOriginal3; rfl
  have retainB : b.val.mem=t.mem := by unfold b prepareCandidate121; rfl
  have lhs' : Corresponds a.val b.val "input0" "input0" (0) (320*64) := by
    intro x fit
    rw [retainA,retainB]
    exact lhs x fit
  have rhs' : Corresponds a.val b.val "vmul" "candidate_vmul" 0 (1024*64) := by
    intro x fit
    rw [retainA,retainB]
    exact rhs x fit
  exact matrixWords3_121 rest rows localRows cols a.val b.val
    (preparedOriginal3 rest rows cols s) (preparedCandidate121 rest localRows cols t)
    lhs' rhs' i j c fit legal row

attribute [local irreducible] resultOriginal3At resultCandidate121At in
theorem pairMatrixResult3_121 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s t a z : State Word)
    (seen : WriteStep (model rest) b original3.surfaceBody "vmm" 327680 s a)
    (other : z = resultCandidate121At rest 32 1024 t)
    (lhs : Corresponds s t "input0" "input0" (0) (320*64))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64)) :
    Corresponds a z "vmm" "candidate_vmm_13" (288*1024) (32*1024) := by
  have thisRun : a = resultOriginal3At rest 320 1024 s :=
    resultOfRun seen (matrixStepOriginal3 rest b fit s).trace.ran
  have rowsAgree (i : Fin 32) (j : Fin 1024) :
      a.mem "vmm" ((288+i.val)*1024+j.val) =
      z.mem "candidate_vmm_13" (i.val*1024+j.val) := by
    let global : Fin 320 := ⟨288+i.val, by have bound := i.isLt; omega⟩
    have firstEq := congrArg (fun x : State Word => x.mem "vmm" ((288+i.val)*1024+j.val)) thisRun
    have lastEq := congrArg (fun x : State Word => x.mem "candidate_vmm_13" (i.val*1024+j.val)) other
    have stepEq := pairMatrixResult3_121At rest 320 32 1024 s t lhs rhs global i j
      (Nat.le_refl _) i.isLt rfl
    exact firstEq.trans (stepEq.trans lastEq.symm)
  exact flatten_relation (by decide : 0<1024) a z "vmm" "candidate_vmm_13" rowsAgree (Nat.le_refl _)

#axiomsClean pairMatrixResult3_121
end
end VeriTile.Triton.FP.ChunkedLM.DX
