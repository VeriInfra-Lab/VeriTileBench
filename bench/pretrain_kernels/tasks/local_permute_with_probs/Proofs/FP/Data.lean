import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense0
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense1
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Dense2
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Weights
import bench.pretrain_kernels.tasks.local_permute_with_probs.Proofs.FP.Addresses

namespace VeriTile.Triton.FP.PermuteProbabilityPair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16 plus16 negativeInput)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

def NarrowedWeight (w : Word) : Prop := w=store16 plus16 ∨ w=store16 weight16
def WidenedWeight (w : Word) : Prop := w=store32 zero32 ∨ w=store32 widenedWeight

private theorem positiveNarrow : FP.cast .bf16 .ieeeValue zero32=plus16 := by decide +kernel
private theorem positiveWiden : FP.cast .fp32 .ieeeValue plus16=zero32 := by decide +kernel
private theorem noNegativeMark : (0 : BitVec 64)≠minus64 := by decide +kernel

private theorem cast_probability (rest : Algebra Word) (p : Option ComputeDType) (w : Word) (known : ProbabilityWord w) :
    NarrowedWeight ((model rest).cast p .real .bf16 w) := by
  rcases known with rfl|rfl
  · left
    change (if (0 : BitVec 64)=minus64 then store16 minus16 else store16 (FP.cast .bf16 .ieeeValue zero32))=_
    rw [if_neg noNegativeMark,positiveNarrow]
  · right
    change (if (0 : BitVec 64)=minus64 then store16 minus16 else store16 (FP.cast .bf16 .ieeeValue uniform32))=_
    rw [if_neg noNegativeMark]
    rfl

private theorem widen_probability (rest : Algebra Word) (p : Option ComputeDType) (w : Word) (known : NarrowedWeight w) :
    WidenedWeight ((model rest).cast p .bf16 .real w) := by
  rcases known with rfl|rfl
  · exact Or.inl (by simp [model,store16,positiveWiden])
  · exact Or.inr (by simp [model,store16,widenedWeight])

private theorem multiply_zero (rest : Algebra Word) (p : Option ComputeDType) (w : Word) (known : WidenedWeight w) :
    (model rest).binary p .real .mul (store32 negative32) w=store32 negative32 := by
  rcases known with rfl|rfl
  · simp [model,store32,signedProducts.2.1]
  · simp [model,store32,signedProducts.2.2.1]

theorem readOriginal0 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "input0" (address 256 2048 i.val)).read .real=negativeInput) :
    (runOriginal0 rest n s).val.mem "vto_copy_1" i.val=Cell.mk .bf16 (store16 minus16) := by
  simp only [runOriginal0]
  rw [PointwiseScratch.dense_at n "vto_copy_1" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readOriginal0

theorem readOriginal1 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (w : Word) (read : (s.mem "vto_copy_1" (address 256 2048 i.val)).read .bf16=w) :
    (runOriginal1 rest n s).val.mem "out" i.val=Cell.mk .bf16 w := by
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readOriginal1

theorem readCandidate6 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "input0" (address 256 2048 i.val)).read .real=negativeInput) :
    (runCandidate6 rest n s).val.mem "candidate_vto_copy_1" i.val=Cell.mk .bf16 (store16 minus16) := by
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_1" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readCandidate6

theorem readCandidate11 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_1" (tokenGatherAddress s i.val)).read .bf16=(store16 minus16)) :
    (runCandidate11 rest n s).val.mem "candidate_vindex_select" i.val=Cell.mk .bf16 (store16 minus16) := by
  simp only [runCandidate11]
  rw [PointwiseScratch.dense_at n "candidate_vindex_select" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  change Cell.mk .bf16 (VeriTile.Triton.FP.PermutePair.castZero rest none .bf16 .bf16
    ((s.mem "candidate_vto_copy_1" (tokenGatherAddress s i.val)).read .bf16))=_
  rw [show (s.mem "candidate_vto_copy_1" (tokenGatherAddress s i.val)).read .bf16=store16 minus16 from read]
  simp [VeriTile.Triton.FP.PermutePair.castZero,store16,signedProducts.1]

#axiomsClean readCandidate11

theorem readCandidate12 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vindex_select" (address 1536 2048 i.val)).read .bf16=(store16 minus16)) :
    (runCandidate12 rest n s).val.mem "candidate_vto_copy_2" i.val=Cell.mk .real (store32 negative32) := by
  simp only [runCandidate12]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_2" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readCandidate12

theorem readCandidate16 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vscatter_add" (address 256 2048 i.val)).read .real=(store32 zero32)) :
    (runCandidate16 rest n s).val.mem "candidate_vto_copy_4" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate16]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_4" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readCandidate16

theorem readCandidate17 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_4" (address 256 2048 i.val)).read .bf16=(store16 plus16)) :
    (runCandidate17 rest n s).val.mem "out" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate17]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [address,tokenGatherAddress,signedRemainder] at read
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,read,store16,store32,positiveNarrow,signedProducts.1]
  all_goals rfl

#axiomsClean readCandidate17

theorem readCandidate5 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (known : ProbabilityWord ((s.mem "candidate_vscatter_1" (address 256 128 i.val)).read .real)) :
    NarrowedWeight ((runCandidate5 rest n s).val.mem "candidate_vto_copy" i.val |>.read .bf16) := by
  have result := cast_probability rest none _ known
  simp only [runCandidate5]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy" _ _ _ i.isLt]
  simpa [model,ofFloat,toFloat,id_eq,Cell.read,address,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex] using result

theorem readCandidate10 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (known : NarrowedWeight ((s.mem "candidate_vto_copy" (weightGatherAddress s i.val)).read .bf16)) :
    NarrowedWeight ((runCandidate10 rest n s).val.mem "candidate_vindex" i.val |>.read .bf16) := by
  simp only [runCandidate10]
  rw [PointwiseScratch.dense_at n "candidate_vindex" _ _ _ i.isLt]
  have read_exact (w : Word) : (Cell.mk .bf16 w).read .bf16=w := rfl
  have cast_exact (w : Word) : VeriTile.Triton.FP.PermutePair.castZero rest none .bf16 .bf16 w=w := rfl
  simp only [read_exact,cast_exact,ofFloat,toFloat,id_eq,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex]
  simpa [weightGatherAddress,signedRemainder] using known

theorem readCandidate13 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (known : NarrowedWeight ((s.mem "candidate_vindex" i.val).read .bf16)) :
    WidenedWeight ((runCandidate13 rest n s).val.mem "candidate_vto_copy_3" i.val |>.read .real) := by
  have result := widen_probability rest none _ known
  simp only [runCandidate13]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_3" _ _ _ i.isLt]
  simpa [model,ofFloat,toFloat,id_eq,Cell.read] using result

theorem readCandidate14 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (negative : (s.mem "candidate_vto_copy_2" (address 1536 2048 i.val)).read .real=store32 negative32)
    (known : WidenedWeight ((s.mem "candidate_vto_copy_3" (i.val/2048%1536)).read .real)) :
    (runCandidate14 rest n s).val.mem "candidate_vmul" i.val = Cell.mk .real (store32 negative32) := by
  have result := multiply_zero rest (some .fp32) _ known
  simp only [runCandidate14]
  rw [PointwiseScratch.dense_at n "candidate_vmul" _ _ _ i.isLt]
  simp only [address] at negative
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,negative]
  exact congrArg (Cell.mk .real) result

#axiomsClean readCandidate5
#axiomsClean readCandidate10
#axiomsClean readCandidate13
#axiomsClean readCandidate14
end
end VeriTile.Triton.FP.PermuteProbabilityPair
