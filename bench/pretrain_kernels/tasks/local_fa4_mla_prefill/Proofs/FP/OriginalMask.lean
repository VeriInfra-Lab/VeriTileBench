import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalScores
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original2
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original3
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original5
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original6
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original7
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CausalRow

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def blockedKey (j : Fin 128) : Bool := decide (j.val ≥ 1)

def maskWord (j : Fin 128) : FP.Value .bf16 := if blockedKey j then mask16 else plus16

def masked16 (j : Fin 128) : FP.Value .bf16 :=
  if j.val=0 then plus16 else if j.val=1 then positiveInf16 else mask16

theorem original_mask_predicate (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin 128)
    (fit : j.val < rows) :
    (runOriginal2 rest rows s).val.mem "vtriu" j.val = Cell.mk .bool (blockedKey j) := by
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal2]
  rw [PointwiseScratch.dense_at rows "vtriu" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,row,lane,Nat.zero_add,blockedKey]
  by_cases c : 1 ≤ j.val
  · simp [c]
    change 0 < j.val
    omega
  · simp [c]
    apply Fin.ext
    omega

theorem original_mask_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (flags : ∀ j : Fin 128, s.mem "vtriu" j.val = Cell.mk .bool (blockedKey j))
    (j : Fin 128) (fit : j.val < rows) :
    (runOriginal3 rest rows s).val.mem "vmasked_fill" j.val = bf16Cell (maskWord j) := by
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal3]
  rw [PointwiseScratch.dense_at rows "vmasked_fill" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,row,lane,Nat.zero_add,Nat.zero_mul,
    ofFloat,toFloat,copy16,mask_literal,zero_literal,narrow32,maskWord,mask16]
  rw [flags j]
  have typed (flag : Bool) : (Cell.mk .bool flag : Cell Word).read .bool = flag := rfl
  simp only [typed]
  by_cases blocked : blockedKey j = Bool.true
  · simp only [if_pos blocked]
    rfl
  · simp only [if_neg blocked]
    rw [show (0.0 : ℝ) = 0 by norm_num,zero_literal,narrow32]
    change bf16Cell (FP.cast .bf16 .ieeeValue zero32)=bf16Cell plus16
    rw [show FP.cast .bf16 .ieeeValue zero32 = plus16 by decide +kernel]

theorem original_scale_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (scores : ∀ j : Fin 128, s.mem "vbmm" j.val = bf16Cell (firstScores j))
    (j : Fin 128) (fit : j.val < rows) :
    (runOriginal5 rest rows s).val.mem "vmul" j.val = bf16Cell (firstScores j) := by
  have base : j.val/131072%2=0 := by have := j.isLt; omega
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal5]
  rw [PointwiseScratch.dense_at rows "vmul" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,base,head,row,lane,Nat.zero_add,Nat.zero_mul,scores j,read_bf16_cell,
    ofFloat,toFloat,copy16,scale_literal,narrow32]
  change bf16Cell (FP.mul .ieeeValue (firstScores j) scale16) = _
  by_cases marked : j.val=1
  · rw [firstScores,if_pos marked,saturated_product.2.2.2.1]
  · simp only [firstScores,if_neg marked]
    exact congrArg bf16Cell (by decide +kernel)

theorem original_apply_mask (rest : Algebra Word) (rows : Nat) (s : State Word)
    (scaled : ∀ j : Fin 128, s.mem "vmul" j.val = bf16Cell (firstScores j))
    (mask : ∀ j : Fin 128, s.mem "vmasked_fill" j.val = bf16Cell (maskWord j))
    (j : Fin 128) (fit : j.val < rows) :
    (runOriginal6 rest rows s).val.mem "vadd" j.val = bf16Cell (masked16 j) := by
  have base : j.val/131072%2=0 := by have := j.isLt; omega
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal6]
  rw [PointwiseScratch.dense_at rows "vadd" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,base,head,row,lane,Nat.zero_add,Nat.zero_mul,scaled j,mask j,read_bf16_cell,
    ofFloat,toFloat,copy16]
  change bf16Cell (FP.add .ieeeValue (firstScores j) (maskWord j)) = _
  by_cases zero : j.val=0
  · simp only [firstScores,maskWord,blockedKey,masked16,zero]
    exact congrArg bf16Cell (by decide +kernel)
  · have masked : 1 ≤ j.val := by omega
    by_cases one : j.val=1
    · simp only [firstScores,maskWord,blockedKey,masked16,if_neg zero,if_pos one,decide_eq_true_eq,masked]
      exact congrArg bf16Cell saturated_product.2.2.1
    · simp only [firstScores,maskWord,blockedKey,masked16,if_neg zero,if_neg one,decide_eq_true_eq,masked]
      exact congrArg bf16Cell (by decide +kernel)

theorem original_logit_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (masked : ∀ j : Fin 128, s.mem "vadd" j.val = bf16Cell (masked16 j))
    (j : Fin 128) (fit : j.val < rows) :
    (runOriginal7 rest rows s).val.mem "vto_copy" j.val = f32Cell (additiveLogit j) := by
  have base : j.val/131072%2=0 := by have := j.isLt; omega
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal7]
  rw [PointwiseScratch.dense_at rows "vto_copy" _ _ _ fit]
  simp only [natLe,natLt,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,base,head,row,lane,Nat.zero_add,Nat.zero_mul,masked j,read_bf16_cell,
    ofFloat,toFloat,widen16]
  change f32Cell (FP.cast .fp32 .ieeeValue (masked16 j)) = _
  by_cases z : j.val=0
  · simp only [masked16,additiveLogit,if_pos z]
    exact congrArg f32Cell (by decide +kernel)
  · by_cases one : j.val=1
    · simp only [masked16,additiveLogit,if_neg z,if_pos one]
      exact congrArg f32Cell saturated_product.2.2.2.2
    · simp only [masked16,additiveLogit,if_neg z,if_neg one]
      exact congrArg f32Cell (by decide +kernel)

#axiomsClean original_mask_predicate
#axiomsClean original_mask_word
#axiomsClean original_scale_word
#axiomsClean original_apply_mask
#axiomsClean original_logit_word
end
end VeriTile.Triton.FP.FA4MLA.Prefill
