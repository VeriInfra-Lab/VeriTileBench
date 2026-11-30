import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.OriginalSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.CandidateSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original6
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original8
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate13
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate60
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate61

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem original_probability_bf16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (prob : ∀ j : Fin 256, s.mem "vsoftmax" j.val=f32Cell nan32) (j : Fin 256) (fit : j.val < rows) :
    (runOriginal6 rest rows s).val.mem "vto_copy_1" j.val=bf16Cell referenceNan := by
  have batch : j.val/2048%4=0 := by have := j.isLt; omega
  have row : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal6]
  rw [PointwiseScratch.dense_at rows "vto_copy_1" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,batch,row,lane,Nat.zero_mul,Nat.zero_add,prob j]
  change Cell.mk .bf16 ((model rest).cast (some .fp32) .real .bf16 (store32 nan32))=_
  rw [narrow32]
  rfl

theorem candidate_probability_bf16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (prob : ∀ j : Fin 256, s.mem "candidate_vsoftmax" j.val=f32Cell candidateProbability)
    (j : Fin 256) (fit : j.val < rows) :
    (runCandidate13 rest rows s).val.mem "candidate_vto_copy_4" j.val=
      bf16Cell finiteWeight := by
  have row : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate13]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_4" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,row,lane,Nat.zero_mul,Nat.zero_add,prob j]
  change Cell.mk .bf16 ((model rest).cast (some .fp32) .real .bf16 (store32 candidateProbability))=_
  rw [narrow32]
  rfl

theorem original_output0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "vbmm_1" 0=bf16Cell referenceNan) (fit : 0 < rows) :
    (runOriginal8 rest rows s).val.mem "out" 0=bf16Cell referenceNan := by
  simp only [runOriginal8]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [score,read_bf16_cell]
  rfl

theorem candidate_concat0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "candidate_vmm" 0=bf16Cell plus16) (fit : 0 < rows) :
    (runCandidate60 rest rows s).val.mem "candidate_vcat" 0=bf16Cell plus16 := by
  simp only [runCandidate60]
  rw [PointwiseScratch.dense_at rows "candidate_vcat" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,natLt,natLe,numericEq,Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,
    Nat.sub_zero,Nat.zero_sub,show 0 < 1 by decide,if_true,copy16]
  rw [score,read_bf16_cell]
  rfl

theorem candidate_output0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "candidate_vcat" 0=bf16Cell plus16) (fit : 0 < rows) :
    (runCandidate61 rest rows s).val.mem "out" 0=bf16Cell plus16 := by
  simp only [runCandidate61]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [score,read_bf16_cell]
  rfl

#axiomsClean original_probability_bf16
#axiomsClean candidate_probability_bf16
#axiomsClean original_output0
#axiomsClean candidate_concat0
#axiomsClean candidate_output0
end
end VeriTile.Triton.FP.FA4MLA.Decode
