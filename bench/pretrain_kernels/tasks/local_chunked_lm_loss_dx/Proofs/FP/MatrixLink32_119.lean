import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.PairMatrix32_119
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixOriginal32Step
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.MatrixCandidate119Step

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MLARotary (WriteStep resultOfRun)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 21500000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem pairMatrixResult32_119At (rest : Algebra Word) (rows localRows cols : Nat) (s t : State Word)
    (lhs : Corresponds s t "vto_copy_3" "candidate_vto_copy_15" (192*1024) (96*1024))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64))
    (i : Fin rows) (j : Fin localRows) (c : Fin cols)
    (fit : cols≤64) (legal : j.val<96) (row : i.val=192+j.val) :
    (resultOriginal32At rest rows cols s).mem "vmm_1" (i.val*64+c.val) =
      (resultCandidate119At rest localRows cols t).mem "candidate_vmm_11" (j.val*64+c.val) := by
  let a := prepareOriginal32 rest rows cols s
  let b := prepareCandidate119 rest localRows cols t
  have retainA : a.val.mem=s.mem := by unfold a prepareOriginal32; rfl
  have retainB : b.val.mem=t.mem := by unfold b prepareCandidate119; rfl
  have lhs' : Corresponds a.val b.val "vto_copy_3" "candidate_vto_copy_15" (192*1024) (96*1024) := by
    intro x fit
    rw [retainA,retainB]
    exact lhs x fit
  have rhs' : Corresponds a.val b.val "vmul" "candidate_vmul" 0 (1024*64) := by
    intro x fit
    rw [retainA,retainB]
    exact rhs x fit
  exact matrixWords32_119 rest rows localRows cols a.val b.val
    (preparedOriginal32 rest rows cols s) (preparedCandidate119 rest localRows cols t)
    lhs' rhs' i j c fit legal row

attribute [local irreducible] resultOriginal32At resultCandidate119At in
theorem pairMatrixResult32_119 (rest : Algebra Word) (b : RegionName → Nat) (fit : Fits b) (s t a z : State Word)
    (seen : WriteStep (model rest) b original32.surfaceBody "vmm_1" 20480 s a)
    (other : z = resultCandidate119At rest 96 64 t)
    (lhs : Corresponds s t "vto_copy_3" "candidate_vto_copy_15" (192*1024) (96*1024))
    (rhs : Corresponds s t "vmul" "candidate_vmul" 0 (1024*64)) :
    Corresponds a z "vmm_1" "candidate_vmm_11" (192*64) (96*64) := by
  have thisRun : a = resultOriginal32At rest 320 64 s :=
    resultOfRun seen (matrixStepOriginal32 rest b fit s).trace.ran
  have rowsAgree (i : Fin 96) (j : Fin 64) :
      a.mem "vmm_1" ((192+i.val)*64+j.val) =
      z.mem "candidate_vmm_11" (i.val*64+j.val) := by
    let global : Fin 320 := ⟨192+i.val, by have bound := i.isLt; omega⟩
    have firstEq := congrArg (fun x : State Word => x.mem "vmm_1" ((192+i.val)*64+j.val)) thisRun
    have lastEq := congrArg (fun x : State Word => x.mem "candidate_vmm_11" (i.val*64+j.val)) other
    have stepEq := pairMatrixResult32_119At rest 320 96 64 s t lhs rhs global i j
      (Nat.le_refl _) i.isLt rfl
    exact firstEq.trans (stepEq.trans lastEq.symm)
  exact flatten_relation (by decide : 0<64) a z "vmm_1" "candidate_vmm_11" rowsAgree (Nat.le_refl _)

#axiomsClean pairMatrixResult32_119
end
end VeriTile.Triton.FP.ChunkedLM.DX
