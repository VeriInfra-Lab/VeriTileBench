import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety3
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety4
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Safety5

namespace VeriTile.Triton.FP.FusedPermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 minus64 minus16 plus16 negativeInput castZero)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 reduceIndex reduceSum address signedRemainder)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


theorem readCandidate20 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vscatter_add" (scatterIndex s i.val)).read .bf16=store16 plus16) :
    (runCandidate20 rest n s).val.mem "candidate_vindex" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate20]
  rw [PointwiseScratch.dense_at n "candidate_vindex" _ _ _ i.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,castZero]
  change Cell.mk .bf16 ((s.mem "candidate_vscatter_add" (scatterIndex s i.val)).read .bf16)=_
  rw [read]

def dataIndex (i : Nat) : Nat := i/262144%256*262144+i/2048%128*2048+i%2048
def reduceAddress (i j : Nat) : Nat := i/2048%256*262144+j*2048+i%2048

theorem dataIndex_bound (i : Nat) : dataIndex i<67108864 := by
  unfold dataIndex
  omega

theorem reduceAddress_bound (i j : Nat) (h : j<128) : reduceAddress i j<67108864 := by
  unfold reduceAddress
  omega

theorem readCandidate21 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vindex" (dataIndex i.val)).read .bf16=store16 plus16) :
    (runCandidate21 rest n s).val.mem "candidate_vto_copy_6" i.val=Cell.mk .real (store32 zero32) := by
  simp only [runCandidate21]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_6" _ _ _ i.isLt]
  simp [dataIndex] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,store16,zeroWords.2.2.2.1]

theorem readCandidate22 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_6" (dataIndex i.val)).read .real=store32 zero32) :
    (runCandidate22 rest n s).val.mem "candidate_vwhere_3" i.val=Cell.mk .real (store32 zero32) := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  simp only [runCandidate22]
  rw [PointwiseScratch.dense_at n "candidate_vwhere_3" _ _ _ i.isLt]
  simp only [dataIndex] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,store32,zero32,decimal,castZero]

theorem readCandidate23 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : ∀ j : Fin 128, (s.mem "candidate_vwhere_3" (reduceAddress i.val j.val)).read .real=store32 zero32) :
    (runCandidate23 rest n s).val.mem "candidate_vsum_3" i.val=Cell.mk .real (store32 zero32) := by
  simp only [runCandidate23]
  rw [PointwiseScratch.dense_at n "candidate_vsum_3" _ _ _ i.isLt]
  let src : Values Word .real [n,128] := fun k => (s.mem "candidate_vwhere_3" (reduceAddress k.1.val k.2.1.val)).read .real
  change Cell.mk .real (reduceSum (shape:=[n,128]) (1:Fin 2) Bool.false src (i,()))=_
  congr 1
  apply reduce_zero
  intro j
  change ((s.mem "candidate_vwhere_3" (reduceAddress i.val j.val)).read .real).f32=zero32
  rw [read j]
  rfl

theorem readCandidate24 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vsum_3" (address 256 2048 i.val)).read .real=store32 zero32) :
    (runCandidate24 rest n s).val.mem "candidate_vto_copy_7" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate24]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_7" _ _ _ i.isLt]
  simp only [address] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,castZero,store32,minus64]

theorem readCandidate25 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_7" (address 256 2048 i.val)).read .bf16=store16 plus16) :
    (runCandidate25 rest n s).val.mem "out" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate25]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [address] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read]

#axiomsClean readCandidate20
#axiomsClean readCandidate21
#axiomsClean readCandidate22
#axiomsClean readCandidate23
#axiomsClean readCandidate24
#axiomsClean readCandidate25
end
end VeriTile.Triton.FP.FusedPermutePair
