import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense0
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense1
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense2
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense3
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense4
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense5
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense6
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense7
import bench.pretrain_kernels.tasks.local_fused_permute_padded.Proofs.FP.Dense8

import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Input

namespace VeriTile.Triton.FP.FusedPermutePaddedPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus16 plus16 minus64 negativeInput castZero)
open VeriTile.Triton.FP.FusedPermutePair (model zeroWords SignedBF16)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices TileShape.boolCount32

def SourceZero (s : State Word) : Prop := ∀ o, (s.mem "input0" o).read .real=negativeInput


theorem copyOriginal (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows)
    (zeros : SourceZero s) :
    (runOriginal3 rest rows s).val.mem "vto_copy_5" i.val=Cell.mk .bf16 (store16 minus16) := by
  have read : (s.mem "input0" (i.val/2048%256*2048+i.val%2048)).read .real=negativeInput := zeros _
  simp only [runOriginal3]
  rw [PointwiseScratch.dense_at rows "vto_copy_5" _ _ _ i.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read,store16,store32,zeroWords.2.2.2.2]
  all_goals rfl

theorem copyCandidate (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows)
    (zeros : SourceZero s) :
    (runCandidate3 rest rows s).val.mem "candidate_vto_copy_5" i.val=Cell.mk .bf16 (store16 minus16) := by
  have read : (s.mem "input0" (i.val/2048%256*2048+i.val%2048)).read .real=negativeInput := zeros _
  simp only [runCandidate3]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_5" _ _ _ i.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read,store16,store32,zeroWords.2.2.2.2]
  all_goals rfl

theorem headOriginal11 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
    (word : Int) (read0 : (s.mem "vcumsum_2" 0).read .int=word) (read1 : (s.mem "vmul_1" 0).read .int=word) :
    (runOriginal11 rest rows s).val.mem "vsub_4" 0=Cell.mk .int 0 := by
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at rows "vsub_4" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0, read1]

theorem headOriginal12 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vscatter" 0).read .bool=Bool.true) :
    (runOriginal12 rest rows s).val.mem "vto_copy_7" 0=Cell.mk .int 1 := by
  simp only [runOriginal12]
  rw [PointwiseScratch.dense_at rows "vto_copy_7" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0]

theorem headOriginal14 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vcumsum_3" 0).read .int=1) :
    (runOriginal14 rest rows s).val.mem "vsub_5" 0=Cell.mk .int 0 := by
  simp only [runOriginal14]
  rw [PointwiseScratch.dense_at rows "vsub_5" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0]

theorem headOriginal15 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vsub_5" 0).read .int=0) (read1 : (s.mem "vsub_4" 0).read .int=0) :
    (runOriginal15 rest rows s).val.mem "vadd_3" 0=Cell.mk .int 0 := by
  simp only [runOriginal15]
  rw [PointwiseScratch.dense_at rows "vadd_3" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0, read1]

theorem headOriginal16 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vscatter" 0).read .bool=Bool.true) (read1 : (s.mem "vadd_3" 0).read .int=0) :
    (runOriginal16 rest rows s).val.mem "vwhere_4" 0=Cell.mk .int 0 := by
  simp only [runOriginal16]
  rw [PointwiseScratch.dense_at rows "vwhere_4" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0, read1]

theorem headOriginal17 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vwhere_4" 0).read .int=0) :
    (runOriginal17 rest rows s).val.mem "veq" 0=Cell.mk .bool Bool.true := by
  simp only [runOriginal17]
  rw [PointwiseScratch.dense_at rows "veq" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0]

theorem headOriginal22 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vany_2" 0).read .bool=Bool.true) (read1 : (s.mem "vindex" 0).read .bf16=store16 minus16) :
    (runOriginal22 rest rows s).val.mem "vwhere_6" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal22]
  rw [PointwiseScratch.dense_at rows "vwhere_6" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0, read1]
  rfl

theorem headOriginal23 (rest : Algebra Word) (rows : Nat) (nonempty : 0<rows) (s : State Word)
     (read0 : (s.mem "vwhere_6" 0).read .bf16=store16 minus16) :
    (runOriginal23 rest rows s).val.mem "out" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal23]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ nonempty]
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,read0]

theorem gatherOriginal (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (copies : ∀ i : Fin 524288, (s.mem "vto_copy_5" i.val).read .bf16=store16 minus16) :
    (runOriginal21 rest rows s).val.mem "vindex" 0=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal21]
  rw [PointwiseScratch.dense_at rows "vindex" _ _ _ positive]
  change Cell.mk .bf16 ((s.mem "vto_copy_5" (originalGatherIndex s 0)).read .bf16)=_
  rw [copies ⟨_,originalGatherIndex_bound s 0⟩]

theorem anyPositive (f : Fin 32768→Bool) (first : f 0=Bool.true) :
    0 < TileShape.boolCount32 f := by
  unfold TileShape.boolCount32
  have bounded : (∑ i, if f i then (1 : Nat) else 0) ≤ 32768 := by
    calc
      _ ≤ ∑ _i : Fin 32768, (1 : Nat) := Finset.sum_le_sum (by intro i _; split <;> omega)
      _ = _ := by simp
  have nonzero : 0 < (∑ i, if f i then (1 : Nat) else 0) := by
    apply Finset.sum_pos'
    · intro _ _
      exact Nat.zero_le _
    · exact ⟨0,Finset.mem_univ _,by simp [first]⟩
  have small : (∑ i, if f i then (1 : Nat) else 0) < 2^32 := by omega
  simpa only [Nat.mod_eq_of_lt small] using nonzero

theorem headOriginal20 (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (first : (s.mem "veq" 0).read .bool=Bool.true) :
    (runOriginal20 rest rows s).val.mem "vany_2" 0=Cell.mk .bool Bool.true := by
  simp only [runOriginal20]
  rw [PointwiseScratch.dense_at rows "vany_2" _ _ _ positive]
  simp only [TileShape.discreteBoolSum, TileShape.insertAxisIndex, Nat.zero_mul, Nat.zero_add]
  change Cell.mk .bool (decide (0<TileShape.boolCount32 (fun j:Fin 32768=>(s.mem "veq" (j.val%32768)).read .bool)))=_
  rw [decide_eq_true (anyPositive _ first)]

theorem maskCandidate (rest : Algebra Word) (rows : Nat) (s : State Word) (i : Fin rows)
    (read : (s.mem "candidate_vto_copy_5" (i.val/262144%256*2048+i.val%2048)).read .bf16=store16 minus16) :
    SignedBF16 ((runCandidate20 rest rows s).val.mem "candidate_vwhere_6" i.val |>.read .bf16) := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  simp only [runCandidate20]
  rw [PointwiseScratch.dense_at rows "candidate_vwhere_6" _ _ _ i.isLt]
  simp [SignedBF16,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,integralMod,integralFloorDiv,castZero,read,store16,store32,decimal,minus64,zeroWords.2.2.2.2]
  cases h : (s.mem "candidate_vto_copy_7" (i.val/262144%256*128+i.val/2048%128)).read .bool <;> simp [h]

theorem headCandidate22 (rest : Algebra Word) (rows : Nat) (positive : 0<rows) (s : State Word)
    (read : (s.mem "candidate_vscatter_add_2" 0).read .bf16=store16 plus16) :
    (runCandidate22 rest rows s).val.mem "out" 0=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate22]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ positive]
  simp only [read, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]

#axiomsClean gatherOriginal
#axiomsClean headOriginal20
#axiomsClean maskCandidate
#axiomsClean headCandidate22
end
end VeriTile.Triton.FP.FusedPermutePaddedPair
