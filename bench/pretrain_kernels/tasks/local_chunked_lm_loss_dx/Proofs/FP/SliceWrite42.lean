import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate42

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem sliceWrite42 (rest : Algebra Word) (rows : Nat) (reference s : State Word)
    (i : Nat) (inside : i < rows) (covered : i < (0+96)*64)
    (blockEq : Corresponds reference s "vmm_1" "candidate_vmm_5" (0*64) (96*64))
 :
    bf16Cell reference "vmm_1" i = (runCandidate42 rest rows s).val.mem "candidate_vslice_scatter" i := by
  simp only [runCandidate42]
  rw [PointwiseScratch.dense_at rows "candidate_vslice_scatter" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    Nat.mod_one,Nat.sub_zero,Nat.zero_le,Nat.add_zero, Nat.zero_add]
  have rowGlobal : i/64 < 320 := by omega
  have noWrap : i/64%320=i/64 := Nat.mod_eq_of_lt rowGlobal
  try rw [noWrap]
  have cond : i/64 < 96 := by omega
  have localIndex : (i/64)%96 = i/64 := Nat.mod_eq_of_lt cond
  have splitAddr : i/64*64+i%64=i := by omega
  have agree := blockEq i covered
  simp only [Nat.zero_mul, Nat.zero_add] at agree
  simp only [cond,decide_true,Bool.true_and,Bool.and_true,true_and,and_true,if_true,localIndex,splitAddr]
  unfold bf16Cell
  rw [←agree]
  rfl

#axiomsClean sliceWrite42
end
end VeriTile.Triton.FP.ChunkedLM.DX
