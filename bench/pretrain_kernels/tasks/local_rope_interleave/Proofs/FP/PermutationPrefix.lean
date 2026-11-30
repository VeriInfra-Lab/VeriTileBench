import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.TailModel
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage7
import bench.pretrain_kernels.tasks.local_rope_interleave.Proofs.FP.Stage20
namespace VeriTile.Triton.FP.RopeLayout.Interleave
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def CorrectPermutation (s : State Word) : Prop :=
  ∀ j, j<128 → (s.mem "candidate_vcat" j).read .int = (permutation j : Int)

theorem permutation_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows)
    (fits : rows≤128) :
    ((runCandidate6 (tailRest rest) rows s).val.mem "candidate_vcat" j.val).read .int =
      (permutation j.val : Int) := by
  simp only [runCandidate6]
  rw [PointwiseScratch.dense_at rows "candidate_vcat" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat]
  rw [permutation_spec j.val (j.isLt.trans_le fits)]
  by_cases low : j.val<64
  · simp [low]
  · have high : 64≤j.val := by omega
    simp [low,Int.natCast_sub high]
    try omega

private theorem concatWords {α : Type} (left right : Nat→α) (j : Nat) (i : HalfCoordinate) (high : Bool)
    (coords : inputCoordinates j = outputLane i high) :
    (if j%128<64 then left (j/262144%2*131072+j/16384%16*8192+j/128%128*64+j%64)
      else right (j/262144%2*131072+j/16384%16*8192+j/128%128*64+(j%128-64)%64)) =
        (if high then right else left) (inputHalf i) := by
  have col := congrArg (fun k : Coordinate=>k.2.2.2.val) coords
  change j%128=(outputLane i high).2.2.2.val at col
  rw [column_of_outputLane] at col
  have base := congrArg (fun k : Coordinate=>k.1.val*131072+k.2.1.val*8192+k.2.2.1.val*64) coords
  dsimp only [inputCoordinates,Prod.fst,Prod.snd,Fin.val_mk] at base
  have bound := i.2.2.2.isLt
  cases high
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero] at col
    have lo : j%128<64 := col ▸ bound
    have off : j%64=i.2.2.2.val := by omega
    rw [if_pos lo,base,off]
    rfl
  · simp only [Bool.true_eq,if_true] at col
    have lo : ¬j%128<64 := by omega
    have off : (j%128-64)%64=i.2.2.2.val := by omega
    rw [if_neg lo,base,off]
    rfl

private def concatAt (s : State Word) (j : Nat) : Word :=
  if j%128<64 then
    (s.mem "vsub" (j/262144%2*131072+j/16384%16*8192+j/128%128*64+j%64)).read .bf16
  else
    (s.mem "vadd" (j/262144%2*131072+j/16384%16*8192+j/128%128*64+(j%128-64)%64)).read .bf16

private theorem original_concat_at (rest : Algebra Word) (rows : Nat) (s : State Word) (j : Fin rows) :
    (runOriginal20 (tailRest rest) rows s).val.mem "vcat_2" j.val=Cell.mk .bf16 (concatAt s j.val) := by
  simp only [runOriginal20]
  rw [PointwiseScratch.dense_at rows "vcat_2" _ _ _ j.isLt]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,ofFloat,toFloat,cast_bfloat]
  rfl

attribute [local irreducible] runOriginal20 in
theorem original_concat20 (rest : Algebra Word) (rows : Nat) (s : State Word) (i : HalfCoordinate) (high : Bool)
    (inside : inputLayout (outputLane i high)<rows) :
    (runOriginal20 (tailRest rest) rows s).val.mem "vcat_2" (inputLayout (outputLane i high)) =
      Cell.mk .bf16 ((s.mem (if high then "vadd" else "vsub") (inputHalf i)).read .bf16) := by
  let j : Fin rows := ⟨inputLayout (outputLane i high),inside⟩
  refine (original_concat_at rest rows s j).trans (congrArg (Cell.mk .bf16) ?_)
  have selected := concatWords (fun j=>(s.mem "vsub" j).read .bf16) (fun j=>(s.mem "vadd" j).read .bf16)
    j.val i high (input_coordinates (outputLane i high))
  refine selected.trans ?_
  cases high <;> rfl

#axiomsClean permutation_at
#axiomsClean original_concat20
end
end VeriTile.Triton.FP.RopeLayout.Interleave
