import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original2Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate2Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate5Flow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ValueDotWords

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA.Prefill (zero_fp32_dot)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
attribute [local irreducible] List.finRange TileShape.allIndices

def QueryConcat (s : State Word) : Prop :=
  ∀ i : Fin 576, s.mem "vcat" i.val=bf16Cell (qOperand i.val)

def KeyConcat (s : State Word) : Prop :=
  ∀ (j : Fin 256) (i : Fin 576), s.mem "vcat_1" (j.val*576+i.val)=bf16Cell (kOperand i.val)

def CandidateQuery (s : State Word) : Prop :=
  ∀ i : Fin 64, s.mem "candidate_vto_copy" i.val=f32Cell (FP.cast .fp32 .ieeeValue (queryLane i.val))

def CandidateKey (s : State Word) : Prop :=
  ∀ (j : Fin 256) (i : Fin 64), s.mem "candidate_vto_copy_1" (j.val*64+i.val)=
    f32Cell (FP.cast .fp32 .ieeeValue (keyLane i.val))

def CandidateQueryZeros (s : State Word) : Prop :=
  ∀ j, j<4096 → s.mem "candidate_vto_copy_2" j=f32Cell zero32

def CandidateKeyZeros (s : State Word) : Prop :=
  ∀ j, j<131072 → s.mem "candidate_vto_copy_3" j=f32Cell zero32

theorem full_operands (i : Nat) : qOperand i = queryLane i ∧ kOperand i=keyLane i := by
  by_cases real : i<64
  · simp only [qOperand,kOperand,if_pos real,and_self]
  · have z : i≠0 := by omega
    have u : i≠1 := by omega
    simp only [qOperand,kOperand,if_neg real,queryLane,keyLane,if_neg z,if_neg u,and_self]

theorem reference_score_row (rest : Algebra Word) (s : State Word) (q : QueryConcat s) (k : KeyConcat s)
    (j : Fin 256) :
    dotCellOrig2 rest (queryMatrixOrig2 (lanes:=576) s 0) (keyMatrixOrig2 s 0)
      ((0:Fin 1),j,PUnit.unit) = bf16Cell positiveInf16 := by
  have left (i : Fin 576) :
      (queryMatrixOrig2 s 0 ((0:Fin 1),i,PUnit.unit)).bf = queryLane i.val := by
    have hi := i.isLt
    have addr : addressLeftOrig2 0 ((0:Fin 1),i,PUnit.unit)=i.val := by
      unfold addressLeftOrig2
      dsimp only
      simp only [Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold queryMatrixOrig2
    rw [addr,q i,read_bf16_cell]
    exact (full_operands i.val).1
  have right (i : Fin 576) :
      (keyMatrixOrig2 s 0 (i,j,PUnit.unit)).bf = keyLane i.val := by
    have hi := i.isLt
    have hj := j.isLt
    have addr : addressRightOrig2 0 (i,j,PUnit.unit)=j.val*576+i.val := by
      unfold addressRightOrig2
      dsimp only
      simp only [Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold keyMatrixOrig2
    rw [addr,k j i,read_bf16_cell]
    exact (full_operands i.val).2
  have product : dotWords16 (queryMatrixOrig2 (lanes:=576) s 0) (keyMatrixOrig2 s 0)
      ((0:Fin 1),j,PUnit.unit)=midpoint := by
    unfold dotWords16
    simp only [left,right]
    exact dot_saturates_when_narrowed 574
  unfold dotCellOrig2
  rw [ordered_dot_bf16,product]
  change bf16Cell (FP.cast .bf16 .ieeeValue midpoint)=_
  rw [casts_and_scales.1]

theorem candidate_score_row (rest : Algebra Word) (s : State Word) (q : CandidateQuery s) (k : CandidateKey s)
    (j : Fin 256) :
    dotCell2 rest (queryMatrix2 (lanes:=64) s 0) (keyMatrix2 s 0)
      ((0:Fin 1),j,PUnit.unit) = f32Cell midpoint := by
  have left (i : Fin 64) :
      (queryMatrix2 s 0 ((0:Fin 1),i,PUnit.unit)).f32 =
        FP.cast .fp32 .ieeeValue (queryLane i.val) := by
    have hi := i.isLt
    have addr : addressLeft2 0 ((0:Fin 1),i,PUnit.unit)=i.val := by
      unfold addressLeft2
      dsimp only
      simp only [Fin.val_zero,Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold queryMatrix2
    rw [addr,q i]
    rfl
  have right (i : Fin 64) :
      (keyMatrix2 s 0 (i,j,PUnit.unit)).f32 = FP.cast .fp32 .ieeeValue (keyLane i.val) := by
    have hi := i.isLt
    have hj := j.isLt
    have addr : addressRight2 0 (i,j,PUnit.unit)=j.val*64+i.val := by
      unfold addressRight2
      dsimp only
      simp only [Nat.zero_mod,Nat.zero_mul,Nat.zero_add]
      omega
    unfold keyMatrix2
    rw [addr,k j i]
    rfl
  have product : dotWords32 (queryMatrix2 (lanes:=64) s 0) (keyMatrix2 s 0)
      ((0:Fin 1),j,PUnit.unit)=midpoint := by
    unfold dotWords32
    simp only [left,right]
    exact dot_saturates_when_narrowed 62
  unfold dotCell2
  rw [ordered_dot_fp32,product]
  rfl

theorem candidate_zero_score_row (rest : Algebra Word) (s : State Word)
    (q : CandidateQueryZeros s) (k : CandidateKeyZeros s) (j : Fin 256) :
    dotCell5 rest (queryMatrix5 (lanes:=512) s 0) (keyMatrix5 s 0)
      ((0:Fin 1),j,PUnit.unit) = f32Cell zero32 := by
  have left (i : Fin 512) :
      (queryMatrix5 s 0 ((0:Fin 1),i,PUnit.unit)).f32=zero32 ∨
        (queryMatrix5 s 0 ((0:Fin 1),i,PUnit.unit)).f32=largest32 := by
    left
    unfold queryMatrix5
    rw [q _ (addressLeft5_bounded _ _)]
    rfl
  have right (i : Fin 512) :
      (keyMatrix5 s 0 (i,j,PUnit.unit)).f32=zero32 := by
    unfold keyMatrix5
    rw [k _ (addressRight5_bounded _ _)]
    rfl
  unfold dotCell5
  rw [ordered_dot_fp32,zero_fp32_dot _ _ _ _ left right]
  rfl

#axiomsClean full_operands
#axiomsClean reference_score_row
#axiomsClean candidate_score_row
#axiomsClean candidate_zero_score_row
end
end VeriTile.Triton.FP.FA4MLA.Decode
