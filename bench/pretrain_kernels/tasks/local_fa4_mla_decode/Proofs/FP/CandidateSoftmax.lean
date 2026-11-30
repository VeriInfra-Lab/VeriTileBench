import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Candidate12
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.SoftmaxValue

namespace VeriTile.Triton.FP.FA4MLA.Decode
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceSum reduceMax reduceIndex)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem candidate_softmax_row (rest : Algebra Word) (rows : Nat) (s : State Word)
    (logits : ∀ t : Fin 256, s.mem "candidate_vmasked_fill" t.val=f32Cell candidateLogit)
    (j : Fin 256) (fit : j.val<rows) :
    (runCandidate12 rest rows s).val.mem "candidate_vsoftmax" j.val = f32Cell candidateProbability := by
  have hj := j.isLt
  have shift1 : j.val/256%8=0 := by omega
  have residue : j.val%256=j.val := Nat.mod_eq_of_lt hj
  simp only [runCandidate12]
  rw [PointwiseScratch.dense_at rows "candidate_vsoftmax" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,
    shift1,residue,Nat.zero_mul,Nat.zero_add,copy32]
  let row : Fin rows := ⟨j.val,fit⟩
  let source : Values Word .real [rows,256] :=
    fun i => (model rest).fp32Load ((s.mem "candidate_vmasked_fill" (i.1.val/256%8*256+i.2.1.val%256)).read .real)
  have reads (k : Fin 256) : source (row,k,PUnit.unit) = store32 candidateLogit := by
    have kr : k.val%256=k.val := Nat.mod_eq_of_lt k.isLt
    simp only [source,row,Fin.val_mk,shift1,kr,Nat.zero_mul,Nat.zero_add,logits]
    rfl
  change Cell.mk .real (softmaxValue rest source row ((s.mem "candidate_vmasked_fill" j.val).read .real)) = _
  rw [logits j]
  change Cell.mk .real (softmaxValue rest source row (store32 candidateLogit)) = _
  have units : (List.finRange 256).foldl (fun a _=>FP.add .ieeeValue a
      (unnormalized rest (some .fp32) candidateLogit candidateLogit).f32) zero32=denominator := by
    rw [(candidate_row_words rest (some .fp32)).2.2]
    exact exact_unit_denominator
  rw [softmaxValue_eval rest source row (fun _=>candidateLogit) j reads candidateLogit denominator
      (constant_row_maximum 255 _ (candidate_row_words rest (some .fp32)).1
        (candidate_row_words rest (some .fp32)).2.1) units]
  rw [(candidate_row_words rest (some .fp32)).2.2]
  rfl

#axiomsClean candidate_softmax_row

end
end VeriTile.Triton.FP.FA4MLA.Decode
