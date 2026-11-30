import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Rows
import bench.pretrain_kernels.tasks.local_chunked_lm_loss_dx.Proofs.FP.Candidate159

namespace VeriTile.Triton.FP.ChunkedLM.DX
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem sliceWrite159 (rest : Algebra Word) (rows : Nat) (reference s : State Word)
    (i : Nat) (inside : i < rows) (covered : i < (288+32)*64)
    (blockEq : Corresponds reference s "vmm_1" "candidate_vmm_14" (288*64) (32*64))
    (prefixEq : BF16Corresponds reference s "vmm_1" "candidate_vslice_scatter_2" (288*64)) :
    bf16Cell reference "vmm_1" i = (runCandidate159 rest rows s).val.mem "candidate_vslice_scatter_3" i := by
  simp only [runCandidate159]
  rw [PointwiseScratch.dense_at rows "candidate_vslice_scatter_3" _ _ _ inside]
  try simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,numeric,natLt,natLe,numericEq,ofFloat,toFloat,Fin.val_mk,
    Nat.mod_one,Nat.sub_zero,Nat.zero_le,Nat.add_zero, Nat.zero_add]
  have rowGlobal : i/64 < 320 := by omega
  have noWrap : i/64%320=i/64 := Nat.mod_eq_of_lt rowGlobal
  try rw [noWrap]
  by_cases earlier : i/64 < 288
  · have addr : i/64*64+i%64=i := by omega
    have agree := prefixEq i (by omega)
    skip
    have disabled : ¬ 288 ≤ i/64 := by omega
    simp only [disabled,decide_false,Bool.false_and,Bool.false_eq_true,false_and,and_false,if_false,addr]
    rw [←agree, bf16Cell, Cell.read_same]
    rfl
  · have picked : 288 ≤ i/64 := by omega
    have inChunk : i/64-288 < 32 := by omega
    have cond : i/64 < 320 := by omega
    have localIndex : (i/64-288)%32 = i/64-288 := Nat.mod_eq_of_lt inChunk
    have splitAddr : (288*64)+((i/64-288)*64+i%64)=i := by omega
    have agree := blockEq ((i/64-288)*64+i%64) (by omega)
    rw [splitAddr] at agree
    simp only [picked,cond,decide_true,Bool.true_and,Bool.and_true,true_and,and_true,if_true,localIndex]
    unfold bf16Cell
    rw [←agree]
    rfl

#axiomsClean sliceWrite159
end
end VeriTile.Triton.FP.ChunkedLM.DX
