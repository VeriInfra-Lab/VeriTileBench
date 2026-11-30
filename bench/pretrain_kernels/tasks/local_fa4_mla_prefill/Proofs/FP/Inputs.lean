import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original0
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Original1
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate0
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate1
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate3
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate4
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SelectedWords

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def finiteWord (largest : Prop) [Decidable largest] : FP.Value .bf16 :=
  if largest then largest16 else plus16

def bf16Cell (a : FP.Value .bf16) : Cell Word := Cell.mk .bf16 (store16 a)

def f32Cell (a : FP.Value .fp32) : Cell Word := Cell.mk .real (store32 a)

structure SelectedInputs (s : State Word) : Prop where
  query : ∀ i, s.mem "input0" i = bf16Cell (finiteWord (i=0))
  key : ∀ i, s.mem "input1" i = bf16Cell (finiteWord (i=64))
  queryValue : ∀ i, s.mem "input2" i = bf16Cell plus16
  keyValue : ∀ i, s.mem "input3" i = bf16Cell plus16

theorem read_bf16_cell (a : FP.Value .bf16) : (bf16Cell a).read .bf16 = store16 a := rfl

theorem original_query_prefix (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (i : Fin 576) (fit : i.val<rows) :
    (runOriginal0 rest rows s).val.mem "vcat" i.val = bf16Cell (finiteWord (i.val=0)) := by
  have hi := i.isLt
  have batch : i.val/589824%2=0 := by omega
  have row : i.val/4608%128=0 := by omega
  have head : i.val/576%8=0 := by omega
  have lane : i.val%576=i.val := by omega
  simp only [runOriginal0]
  rw [PointwiseScratch.dense_at rows "vcat" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,copy16,batch,row,head,lane,
    Nat.zero_mul,Nat.zero_add,Nat.sub_zero]
  by_cases first : i.val<64
  · rw [if_pos first,Nat.mod_eq_of_lt first,selected.query,read_bf16_cell]
    rfl
  · rw [if_neg first,selected.queryValue,read_bf16_cell,finiteWord,if_neg (show i.val≠0 by omega)]
    rfl

theorem original_key_prefix (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (q : Fin 128) (i : Fin 576) (fit : q.val*576+i.val<rows) :
    (runOriginal1 rest rows s).val.mem "vcat_1" (q.val*576+i.val) =
      bf16Cell (finiteWord (q.val=1 ∧ i.val=0)) := by
  have hi := i.isLt
  have hq := q.isLt
  have batch : (q.val*576+i.val)/73728%2=0 := by omega
  have row : (q.val*576+i.val)/576%128=q.val := by omega
  have lane : (q.val*576+i.val)%576=i.val := by omega
  simp only [runOriginal1]
  rw [PointwiseScratch.dense_at rows "vcat_1" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,copy16,batch,row,lane,
    Nat.zero_mul,Nat.zero_add,Nat.sub_zero]
  by_cases first : i.val<64
  · have lane64 : (q.val*576+i.val)%64=i.val%64 := by omega
    rw [if_pos first,lane64,Nat.mod_eq_of_lt first,selected.key,read_bf16_cell]
    have distinguish : (q.val*64+i.val=64) ↔ (q.val=1 ∧ i.val=0) := by omega
    simp only [bf16Cell,finiteWord,distinguish]
  · rw [if_neg first,selected.keyValue,read_bf16_cell,finiteWord,if_neg (show ¬ (q.val=1 ∧ i.val=0) by omega)]
    rfl

theorem candidate_query_prefix (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (i : Fin 64) (fit : i.val<rows) :
    (runCandidate0 rest rows s).val.mem "candidate_vto_copy" i.val =
      f32Cell (FP.cast .fp32 .ieeeValue (finiteWord (i.val=0))) := by
  have hi := i.isLt
  have row : i.val/64%128=0 := by omega
  have head : i.val/8192%8=0 := by omega
  have lane : i.val%64=i.val := by omega
  simp only [runCandidate0]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,row,head,lane,
    Nat.zero_mul,Nat.zero_add,selected.query,read_bf16_cell,widen16,f32Cell]

theorem candidate_key_prefix (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (q : Fin 128) (i : Fin 64) (fit : q.val*64+i.val<rows) :
    (runCandidate1 rest rows s).val.mem "candidate_vto_copy_1" (q.val*64+i.val) =
      f32Cell (FP.cast .fp32 .ieeeValue (finiteWord (q.val=1 ∧ i.val=0))) := by
  have hi := i.isLt
  have hq := q.isLt
  have row : (q.val*64+i.val)/64%128=q.val := by omega
  have lane : (q.val*64+i.val)%64=i.val := by omega
  have distinguish : (q.val*64+i.val=64) ↔ (q.val=1 ∧ i.val=0) := by omega
  simp only [runCandidate1]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_1" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,row,lane,
    selected.key,read_bf16_cell,widen16,f32Cell,finiteWord,distinguish]

theorem candidate_query_values (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (i : Nat) (fit : i<rows) :
    (runCandidate3 rest rows s).val.mem "candidate_vto_copy_2" i=f32Cell zero32 := by
  simp only [runCandidate3]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_2" _ _ _ fit]
  simp only [selected.queryValue,read_bf16_cell,toFloat,ofFloat,widen16,f32Cell]
  rw [show FP.cast .fp32 .ieeeValue plus16=zero32 by decide +kernel]

theorem candidate_key_values (rest : Algebra Word) (rows : Nat) (s : State Word)
    (selected : SelectedInputs s) (i : Nat) (fit : i<rows) :
    (runCandidate4 rest rows s).val.mem "candidate_vto_copy_3" i=f32Cell zero32 := by
  simp only [runCandidate4]
  rw [PointwiseScratch.dense_at rows "candidate_vto_copy_3" _ _ _ fit]
  simp only [selected.keyValue,read_bf16_cell,toFloat,ofFloat,widen16,f32Cell]
  rw [show FP.cast .fp32 .ieeeValue plus16=zero32 by decide +kernel]

#axiomsClean original_query_prefix
#axiomsClean original_key_prefix
#axiomsClean candidate_query_prefix
#axiomsClean candidate_key_prefix
#axiomsClean candidate_query_values
#axiomsClean candidate_key_values
end
end VeriTile.Triton.FP.FA4MLA.Prefill
