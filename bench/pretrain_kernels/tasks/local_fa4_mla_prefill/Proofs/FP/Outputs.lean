import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.OriginalSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.CandidateSoftmax
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original9
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original11
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate13
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate30
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate31

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def nan16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue nan32
def unit16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue one32

theorem original_probability_bf16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (prob : ∀ j : Fin 128, s.mem "vsoftmax" j.val=f32Cell nan32) (j : Fin 128) (fit : j.val < rows) :
    (runOriginal9 rest rows s).val.mem "vto_copy_1" j.val=bf16Cell nan16 := by
  have batch : j.val/131072%2=0 := by have := j.isLt; omega
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runOriginal9]
  rw [PointwiseScratch.dense_at rows "vto_copy_1" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,batch,head,row,lane,Nat.zero_mul,Nat.zero_add,prob j]
  change Cell.mk .bf16 ((model rest).cast (some .fp32) .real .bf16 (store32 nan32))=_
  rw [narrow32]
  rfl

theorem candidate_probability_bf16 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (prob : ∀ j : Fin 128, s.mem "candidate_vsoftmax" j.val=f32Cell (if j.val=0 then one32 else zero32))
    (j : Fin 128) (fit : j.val < rows) :
    (runCandidate13 rest rows s).val.mem "candidate_vto_copy_4" j.val=
      bf16Cell (if j.val=0 then unit16 else plus16) := by
  have head : j.val/16384%8=0 := by have := j.isLt; omega
  have row : j.val/128%128=0 := by have := j.isLt; omega
  have lane : j.val%128=j.val := Nat.mod_eq_of_lt j.isLt
  simp only [runCandidate13]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_4" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,head,row,lane,Nat.zero_mul,Nat.zero_add,prob j]
  change Cell.mk .bf16 ((model rest).cast (some .fp32) .real .bf16 (store32 (if j.val=0 then one32 else zero32)))=_
  rw [narrow32]
  by_cases first : j.val=0
  · simp only [if_pos first,unit16,bf16Cell]
  · simp only [if_neg first,bf16Cell,show FP.cast .bf16 .ieeeValue zero32=plus16 by decide +kernel]

theorem original_output0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "vbmm_1" 0=bf16Cell nan16) (fit : 0 < rows) :
    (runOriginal11 rest rows s).val.mem "out" 0=bf16Cell nan16 := by
  simp only [runOriginal11]
  rw [PointwiseScratch.dense_at rows "out" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
  rw [score,read_bf16_cell]
  rfl

theorem candidate_concat0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "candidate_vmm" 0=bf16Cell plus16) (fit : 0 < rows) :
    (runCandidate30 rest rows s).val.mem "candidate_vcat" 0=bf16Cell plus16 := by
  simp only [runCandidate30]
  rw [PointwiseScratch.dense_at rows "candidate_vcat" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,integralFloorDiv,integralMod,
    ofFloat,toFloat,natLt,natLe,numericEq,Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,
    Nat.sub_zero,Nat.zero_sub,show 0 < 128 by decide,if_true,copy16]
  rw [score,read_bf16_cell]
  rfl

theorem candidate_output0 (rest : Algebra Word) (rows : Nat) (s : State Word)
    (score : s.mem "candidate_vcat" 0=bf16Cell plus16) (fit : 0 < rows) :
    (runCandidate31 rest rows s).val.mem "out" 0=bf16Cell plus16 := by
  simp only [runCandidate31]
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
end VeriTile.Triton.FP.FA4MLA.Prefill
