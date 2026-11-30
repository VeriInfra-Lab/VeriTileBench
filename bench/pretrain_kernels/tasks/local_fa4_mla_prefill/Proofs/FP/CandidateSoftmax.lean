import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Candidate12
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceSum reduceMax reduceIndex)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_softmax_row (rest : Algebra Word) (rows : Nat) (s : State Word)
    (logits : ∀ t : Fin 128, s.mem "candidate_vmasked_fill" t.val=f32Cell (replacementLogit t))
    (j : Fin 128) (fit : j.val<rows) :
    (runCandidate12 rest rows s).val.mem "candidate_vsoftmax" j.val = f32Cell (if j.val=0 then one32 else zero32) := by
  have hj := j.isLt
  have shift0 : j.val/16384%8=0 := by omega
  have shift1 : j.val/128%128=0 := by omega
  have residue : j.val%128=j.val := Nat.mod_eq_of_lt hj
  simp only [runCandidate12]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,
    shift0,shift1,residue,Nat.zero_mul,Nat.zero_add,copy32]
  let row : Fin rows := ⟨j.val,fit⟩
  let source : Values Word .real [rows,128] :=
    fun i => (model rest).fp32Load ((s.mem "candidate_vmasked_fill" (i.1.val/16384%8*16384+i.1.val/128%128*128+i.2.1.val%128)).read .real)
  have reads (k : Fin 128) : source (row,k,PUnit.unit) = store32 (replacementLogit k) := by
    have kr : k.val%128=k.val := Nat.mod_eq_of_lt k.isLt
    simp only [source,row,Fin.val_mk,shift0,shift1,kr,Nat.zero_mul,Nat.zero_add,logits]
    rfl
  change Cell.mk .real (softmaxValue rest source row ((s.mem "candidate_vmasked_fill" j.val).read .real)) = _
  rw [logits j]
  change Cell.mk .real (softmaxValue rest source row (store32 (replacementLogit j))) = _
  rw [softmaxValue_eval rest source row replacementLogit j reads zero32 one32
    replacement_maximum (replacement_denominator rest (some .fp32)),replacement_normalized]
  rfl

#axiomsClean candidate_softmax_row

end
end VeriTile.Triton.FP.FA4MLA.Prefill
