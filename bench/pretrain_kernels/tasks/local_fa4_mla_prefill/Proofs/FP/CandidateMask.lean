import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate6
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate7
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate8
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate9
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate10
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate11
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CausalRow

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_score_sum (rest : Algebra Word) (rows : Nat) (s : State Word)
    (a : s.mem "candidate_vbmm" 0 = f32Cell zero32) (b : s.mem "candidate_vbmm_1" 0 = f32Cell zero32)
    (fit : 0 < rows) :
    (runCandidate6 rest rows s).val.mem "candidate_vadd" 0=f32Cell zero32 := by
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at rows "candidate_vadd" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Fin.val_mk]
  rw [a,b]
  change f32Cell (FP.add .ieeeValue zero32 zero32) = _
  exact congrArg f32Cell (by decide +kernel)

theorem candidate_score_scale (rest : Algebra Word) (rows : Nat) (s : State Word)
    (a : s.mem "candidate_vadd" 0 = f32Cell zero32) (fit : 0 < rows) :
    (runCandidate7 rest rows s).val.mem "candidate_vmul" 0=f32Cell zero32 := by
  simp only [runCandidate7]
  rw [PointwiseScratch.dense_at rows "candidate_vmul" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Fin.val_mk,scale_literal]
  rw [a]
  change f32Cell (FP.mul .ieeeValue zero32 scale32) = _
  exact congrArg f32Cell (by decide +kernel)

theorem candidate_position_base (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 0 < rows) :
    (runCandidate8 rest rows s).val.mem "candidate_vadd_1" 0=Cell.mk .int 128 := by
  simp only [runCandidate8]
  rw [PointwiseScratch.dense_at rows "candidate_vadd_1" _ _ _ fit]
  rfl

theorem candidate_position_word (rest : Algebra Word) (rows : Nat) (s : State Word)
    (base : s.mem "candidate_vadd_1" 0=Cell.mk .int 128) (fit : 0 < rows) :
    (runCandidate9 rest rows s).val.mem "candidate_vsub" 0=Cell.mk .int 0 := by
  simp only [runCandidate9]
  rw [PointwiseScratch.dense_at rows "candidate_vsub" _ _ _ fit]
  simp only [numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,Fin.val_mk]
  rw [base]
  rfl

theorem candidate_mask_predicate (rest : Algebra Word) (rows : Nat) (s : State Word)
    (position : s.mem "candidate_vsub" 0=Cell.mk .int 0) (j : Fin 128) (fit : j.val<rows) :
    (runCandidate10 rest rows s).val.mem "candidate_vgt" j.val =
      Cell.mk .bool (decide (j.val≠0)) := by
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate10]
  rw [PointwiseScratch.dense_at rows "candidate_vgt" _ _ _ fit]
  simp only [natLt,natLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,row,lane,Fin.val_mk]
  rw [position]
  by_cases zero : j.val=0
  · simp [zero]
  · have pos : 0<j.val := by omega
    simp [zero,pos]
    change 0 < (j.val : Int) % 128
    have nonnegative : 0 ≤ (j.val : Int) := by exact_mod_cast (Nat.zero_le j.val)
    have small : (j.val : Int) < (128 : Int) := by exact_mod_cast j.isLt
    calc
      (0 : Int) < (j.val : Int) := by exact_mod_cast pos
      _ = (j.val : Int) % 128 := (Int.emod_eq_of_lt nonnegative small).symm

theorem candidate_replaces_mask (rest : Algebra Word) (rows : Nat) (s : State Word)
    (flags : ∀ j : Fin 128, s.mem "candidate_vgt" j.val=Cell.mk .bool (decide (j.val≠0)))
    (visible : s.mem "candidate_vmul" 0 = f32Cell zero32) (j : Fin 128) (fit : j.val<rows) :
    (runCandidate11 rest rows s).val.mem "candidate_vmasked_fill" j.val = f32Cell (replacementLogit j) := by
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate11]
  rw [PointwiseScratch.dense_at rows "candidate_vmasked_fill" _ _ _ fit]
  simp only [natLt,natLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralFloorDiv,integralMod,row,head,lane,Nat.zero_add,Nat.zero_mul,
    ofFloat,toFloat,copy32,replacementLogit,Fin.val_mk]
  rw [flags j]
  have typed (flag : Bool) : (Cell.mk .bool flag : Cell Word).read .bool = flag := rfl
  simp only [typed]
  by_cases zero : j.val=0
  · simp only [zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,if_true]
    rw [visible]
    rfl
  · simp only [zero,ne_eq,not_false_eq_true,decide_true,if_true,if_false]
    rfl

#axiomsClean candidate_score_sum
#axiomsClean candidate_score_scale
#axiomsClean candidate_position_base
#axiomsClean candidate_position_word
#axiomsClean candidate_mask_predicate
#axiomsClean candidate_replaces_mask
end
end VeriTile.Triton.FP.FA4MLA.Prefill
