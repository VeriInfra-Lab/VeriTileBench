import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety0
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety1
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety2
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety3
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety4
import bench.pretrain_kernels.tasks.local_fused_unpermute_padded.Proofs.FP.Safety5
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Output
import bench.pretrain_kernels.tasks.local_fused_permute.Proofs.FP.Input

namespace VeriTile.Triton.FP.FusedUnpermutePair
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word verifiedLoopStmt store16 store32 plus16 minus16 minus64 castZero negativeInput)
open VeriTile.Triton.FP.PermuteProbabilityPair (model zero32 reduceIndex reduceSum address signedRemainder
  NarrowedWeight WidenedWeight widenedWeight weight16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

open VeriTile.Triton.FP.FusedPermutePair (zeroWords reduce_zero SignedBF16
  dataIndex dataIndex_bound reduceAddress reduceAddress_bound)

theorem readCandidate27 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vscatter_add" (scatterIndex s i.val)).read .bf16=store16 plus16) :
    (runCandidate27 rest n s).val.mem "candidate_vindex" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate27]
  rw [PointwiseScratch.dense_at n "candidate_vindex" _ _ _ i.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,castZero]
  change Cell.mk .bf16 ((s.mem "candidate_vscatter_add" (scatterIndex s i.val)).read .bf16)=_
  rw [read]

#axiomsClean readCandidate27

theorem readCandidate28 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vindex" (dataIndex i.val)).read .bf16=store16 plus16) :
    (runCandidate28 rest n s).val.mem "candidate_vto_copy_6" i.val=Cell.mk .real (store32 zero32) := by
  simp only [runCandidate28]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_6" _ _ _ i.isLt]
  simp [dataIndex] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,store16,zeroWords.2.2.2.1]

#axiomsClean readCandidate28

theorem readCandidate29 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_6" (dataIndex i.val)).read .real=store32 zero32) :
    (runCandidate29 rest n s).val.mem "candidate_vwhere_4" i.val=Cell.mk .real (store32 zero32) := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  simp only [runCandidate29]
  rw [PointwiseScratch.dense_at n "candidate_vwhere_4" _ _ _ i.isLt]
  simp only [dataIndex] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,store32,zero32,decimal,castZero]

#axiomsClean readCandidate29

theorem readCandidate32 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : ∀ j : Fin 128, (s.mem "candidate_vmul_1" (reduceAddress i.val j.val)).read .real=store32 zero32) :
    (runCandidate32 rest n s).val.mem "candidate_vsum_3" i.val=Cell.mk .real (store32 zero32) := by
  simp only [runCandidate32]
  rw [PointwiseScratch.dense_at n "candidate_vsum_3" _ _ _ i.isLt]
  let src : Values Word .real [n,128] := fun k => (s.mem "candidate_vmul_1" (reduceAddress k.1.val k.2.1.val)).read .real
  change Cell.mk .real (reduceSum (shape:=[n,128]) (1:Fin 2) Bool.false src (i,()))=_
  congr 1
  apply reduce_zero
  intro j
  change ((s.mem "candidate_vmul_1" (reduceAddress i.val j.val)).read .real).f32=zero32
  rw [read j]
  rfl

#axiomsClean readCandidate32

theorem readCandidate33 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vsum_3" (address 256 2048 i.val)).read .real=store32 zero32) :
    (runCandidate33 rest n s).val.mem "candidate_vto_copy_8" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate33]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_8" _ _ _ i.isLt]
  simp only [address] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read,castZero,store32,minus64,zeroWords.2.2.2.2]

#axiomsClean readCandidate33

theorem readCandidate34 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_8" (address 256 2048 i.val)).read .bf16=store16 plus16) :
    (runCandidate34 rest n s).val.mem "out" i.val=Cell.mk .bf16 (store16 plus16) := by
  simp only [runCandidate34]
  rw [PointwiseScratch.dense_at n "out" _ _ _ i.isLt]
  simp only [address] at read
  simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,read]

#axiomsClean readCandidate34

theorem readCandidate23 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (read : (s.mem "candidate_vto_copy_1" (i.val/262144%256*2048+i.val%2048)).read .bf16=store16 minus16) :
    SignedBF16 ((runCandidate23 rest n s).val.mem "candidate_vwhere_2" i.val |>.read .bf16) := by
  have decimal : (0.0 : ℝ)=0 := by norm_num
  simp only [runCandidate23]
  rw [PointwiseScratch.dense_at n "candidate_vwhere_2" _ _ _ i.isLt]
  simp [SignedBF16,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    ofFloat,toFloat,integralMod,integralFloorDiv,castZero,read,store16,store32,decimal,minus64,zeroWords.2.2.2.2]
  cases h : (s.mem "candidate_vto_copy_3" (i.val/262144%256*128+i.val/2048%128)).read .bool <;> simp [h, plus16, (show FP.cast .bf16 .ieeeValue (FP.Value.zero .fp32)=FP.Value.zero .bf16 from zeroWords.2.2.2.2)]

#axiomsClean readCandidate23

def weightIndex (i : Nat) : Nat := i/262144%256*128+i/2048%128
theorem weightIndex_bound (i : Nat) : weightIndex i<32768 := by
  unfold weightIndex
  omega

private theorem widen_weight (rest : Algebra Word) (p : Option ComputeDType) (w : Word)
    (known : NarrowedWeight w) : WidenedWeight ((model rest).cast p .bf16 .real w) := by
  rcases known with rfl|rfl
  · exact Or.inl (by simp [model,store16,zeroWords.2.2.2.1])
  · exact Or.inr (by simp [model,store16,widenedWeight])

theorem readCandidate30 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (known : NarrowedWeight ((s.mem "candidate_vto_copy" (address 256 128 i.val)).read .bf16)) :
    WidenedWeight ((runCandidate30 rest n s).val.mem "candidate_vto_copy_7" i.val |>.read .real) := by
  have result := widen_weight rest none _ known
  simp only [runCandidate30]
  rw [PointwiseScratch.dense_at n "candidate_vto_copy_7" _ _ _ i.isLt]
  simpa [model,ofFloat,toFloat,id_eq,Cell.read,address,integralMod,integralFloorDiv,
    bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex] using result

theorem readCandidate31 (rest : Algebra Word) (n : Nat) (s : State Word) (i : Fin n)
    (zero : (s.mem "candidate_vwhere_4" (dataIndex i.val)).read .real=store32 zero32)
    (known : WidenedWeight ((s.mem "candidate_vto_copy_7" (weightIndex i.val)).read .real)) :
    (runCandidate31 rest n s).val.mem "candidate_vmul_1" i.val=Cell.mk .real (store32 zero32) := by
  have result := multiply_zero rest (some .fp32) _ known
  simp only [runCandidate31]
  rw [PointwiseScratch.dense_at n "candidate_vmul_1" _ _ _ i.isLt]
  simp only [dataIndex] at zero
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,
    integralMod,integralFloorDiv,id_eq,zero]
  exact congrArg (Cell.mk .real) result

#axiomsClean readCandidate30
#axiomsClean readCandidate31
end
end VeriTile.Triton.FP.FusedUnpermutePair
