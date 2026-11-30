import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety0
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety3

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16 plus16 negativeInput castZero)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex reduceSum address signedRemainder)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem readOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "input0" (address 256 2048 i.val)).read .real=negativeInput) :
    (runOriginal0 rest n s).val.mem "vto_copy_1" i.val=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal0]
  rw [PointwiseScratch.dense_at n "vto_copy_1" _ _ _ i.isLt]
  simp only [address] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,zeroWords.2.2.2.2]
  all_goals rfl

#axiomsClean readOriginal0

theorem readOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (w : Word) (read : (s.mem "vto_copy_1" (address 256 2048 i.val)).read .bf16=w) :
    (runOriginal1 rest n s).val.mem "out" i.val=Cell.mk .bf16 w := by
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [address] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,zeroWords.2.2.2.2]
  all_goals rfl

#axiomsClean readOriginal1

theorem readCandidate3 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "input0" (address 256 2048 i.val)).read .real=negativeInput) :
    (runCandidate3 rest n s).val.mem "candidate_vto_copy_1" i.val=Cell.mk .bf16 (store16 minus16) := by
  simp only [runCandidate3]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_1" _ _ _ i.isLt]
  simp only [address] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,zeroWords.2.2.2.2]
  all_goals rfl

#axiomsClean readCandidate3


def SignedBF16 (x : Word) : Prop := x=store16 minus16 ∨ x=store16 plus16

theorem readCandidate16 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_1" (i.val/262144%256*2048+i.val%2048)).read .bf16=store16 minus16) :
    SignedBF16 ((runCandidate16 rest n s).val.mem "candidate_vwhere_2" i.val |>.read .bf16) := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  simp only [runCandidate16]
  rw [PointwiseScratch.dense_at n "candidate_vwhere_2" _ _ _ i.isLt]
  simp [SignedBF16,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,integralMod,integralFloorDiv,castZero,read,store16,store32,decimal,minus64]
  cases h : (s.mem "candidate_vto_copy_3" (i.val/262144%256*128+i.val/2048%128)).read .bool <;> simp [h]

#axiomsClean readCandidate16
end
end VeriTile.Triton.FP.FusedPermutePair
