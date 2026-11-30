import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original3
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original4
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate6
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate7
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate8
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate9
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate10
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate11

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem reference_scale (rest : Algebra Word) (rows : Nat) (s : State Word)
    (scores : ∀ j : Fin 256, s.mem "vbmm" j.val=bf16Cell positiveInf16)
    (j : Fin 256) (fit : j.val<rows) :
    (runOriginal3 rest rows s).val.mem "vmul" j.val=bf16Cell positiveInf16 := by
  have base : j.val/2048%4=0 := by have := j.isLt; omega
  have row : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal3]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,base,row,lane,Nat.zero_add,Nat.zero_mul,scores j,read_bf16_cell,
    toFloat,ofFloat,copy16,scale_literal,narrow32]
  change bf16Cell (FP.mul .ieeeValue positiveInf16 scale16)=_
  rw [casts_and_scales.2.1]

theorem reference_widen (rest : Algebra Word) (rows : Nat) (s : State Word)
    (scores : ∀ j : Fin 256, s.mem "vmul" j.val=bf16Cell positiveInf16)
    (j : Fin 256) (fit : j.val<rows) :
    (runOriginal4 rest rows s).val.mem "vto_copy" j.val=f32Cell positiveInfinity := by
  have base : j.val/2048%4=0 := by have := j.isLt; omega
  have row : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal4]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,base,row,lane,Nat.zero_add,Nat.zero_mul,scores j,read_bf16_cell,
    toFloat,ofFloat,widen16,f32Cell,casts_and_scales.2.2.1]

theorem candidate_sum (rest : Algebra Word) (rows : Nat) (s : State Word)
    (a : ∀ j : Fin 256, s.mem "candidate_vbmm" j.val=f32Cell midpoint)
    (b : ∀ j : Fin 256, s.mem "candidate_vbmm_1" j.val=f32Cell zero32)
    (j : Fin 256) (fit : j.val<rows) :
    (runCandidate6 rest rows s).val.mem "candidate_vadd" j.val=f32Cell midpoint := by
  have group : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,group,lane,Nat.zero_mul,Nat.zero_add,Fin.val_mk]
  rw [a j,b j]
  change f32Cell (FP.add .ieeeValue midpoint zero32) = _
  rw [casts_and_scales.2.2.2.1]

theorem candidate_scale (rest : Algebra Word) (rows : Nat) (s : State Word)
    (a : ∀ j : Fin 256, s.mem "candidate_vadd" j.val=f32Cell midpoint)
    (j : Fin 256) (fit : j.val<rows) :
    (runCandidate7 rest rows s).val.mem "candidate_vmul" j.val=f32Cell candidateLogit := by
  have group : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate7]
  rw [PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,group,lane,Nat.zero_mul,Nat.zero_add,Fin.val_mk,scale_literal]
  rw [a j]
  rfl

theorem candidate_position_base (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 0 < rows) :
    (runCandidate8 rest rows s).val.mem "candidate_vadd_1" 0=Cell.mk .int 256 := by
  simp only [runCandidate8]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ fit]
  try rfl

theorem candidate_position_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (base : s.mem "candidate_vadd_1" 0=Cell.mk .int 256) (fit : 0 < rows) :
    (runCandidate9 rest rows s).val.mem "candidate_vsub" 0=Cell.mk .int 255 := by
  simp only [runCandidate9]
  rw [PointwiseScratch.dense_at rows "candidate_vsub" _ _ _ fit]
  rw [base]
  rfl

theorem candidate_mask_predicate (rest : Algebra Word) (rows : Nat) (s : State Word)
    (position : s.mem "candidate_vsub" 0=Cell.mk .int 255) (j : Fin 256) (fit : j.val<rows) :
    (runCandidate10 rest rows s).val.mem "candidate_vgt" j.val=Cell.mk .bool Bool.false := by
  simp only [runCandidate10]
  rw [PointwiseScratch.dense_at rows "candidate_vgt" _ _ _ fit]
  simp only [natLt,natLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,Fin.val_mk]
  rw [position]
  simp
  exact Nat.le_of_lt_succ j.isLt

theorem candidate_visible_logits (rest : Algebra Word) (rows : Nat) (s : State Word)
    (flags : ∀ j : Fin 256, s.mem "candidate_vgt" j.val=Cell.mk .bool Bool.false)
    (logits : ∀ j : Fin 256, s.mem "candidate_vmul" j.val=f32Cell candidateLogit)
    (j : Fin 256) (fit : j.val<rows) :
    (runCandidate11 rest rows s).val.mem "candidate_vmasked_fill" j.val=f32Cell candidateLogit := by
  have group : j.val/256%8=0 := by have := j.isLt; omega
  have lane : j.val%256=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate11]
  rw [PointwiseScratch.dense_at rows "candidate_vmasked_fill" _ _ _ fit]
  simp only [natLt,natLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,group,lane,Nat.zero_add,Nat.zero_mul,ofFloat,toFloat,copy32,Fin.val_mk]
  rw [flags j,logits j]
  rfl

#axiomsClean reference_scale
#axiomsClean reference_widen
#axiomsClean candidate_sum
#axiomsClean candidate_scale
#axiomsClean candidate_position_base
#axiomsClean candidate_position_word
#axiomsClean candidate_mask_predicate
#axiomsClean candidate_visible_logits
end
end VeriTile.Triton.FP.FA4MLA.Decode
