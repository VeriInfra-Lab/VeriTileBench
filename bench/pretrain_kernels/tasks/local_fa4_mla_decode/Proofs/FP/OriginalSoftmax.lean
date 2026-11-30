import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Inputs
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Original5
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

theorem original_softmax_row (rest : Algebra Word) (rows : Nat) (s : State Word)
    (logits : ∀ t : Fin 256, s.mem "vto_copy" t.val=f32Cell positiveInfinity)
    (j : Fin 256) (fit : j.val<rows) :
    (runOriginal5 rest rows s).val.mem "vsoftmax" j.val = f32Cell nan32 := by
  have hj := j.isLt
  have shift1 : j.val/2048%4=0 := by omega
  have shift2 : j.val/256%8=0 := by omega
  have residue : j.val%256=j.val := Nat.mod_eq_of_lt hj
  simp only [runOriginal5]
  rw [PointwiseScratch.dense_at rows "vsoftmax" _ _ _ fit]
  simp only [bop,Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,
    integralMod,integralFloorDiv,natLt,natLe,numericEq,ofFloat,toFloat,
    shift1,shift2,residue,Nat.zero_mul,Nat.zero_add,copy32]
  let row : Fin rows := ⟨j.val,fit⟩
  let source : Values Word .real [rows,256] :=
    fun i => (model rest).fp32Load ((s.mem "vto_copy" (i.1.val/2048%4*2048+i.1.val/256%8*256+i.2.1.val%256)).read .real)
  have reads (k : Fin 256) : source (row,k,PUnit.unit) = store32 positiveInfinity := by
    have kr : k.val%256=k.val := Nat.mod_eq_of_lt k.isLt
    simp only [source,row,Fin.val_mk,shift1,shift2,kr,Nat.zero_mul,Nat.zero_add,logits]
    rfl
  change Cell.mk .real (softmaxValue rest source row ((s.mem "vto_copy" j.val).read .real)) = _
  rw [logits j]
  change Cell.mk .real (softmaxValue rest source row (store32 positiveInfinity)) = _
  have units : (List.finRange 256).foldl (fun a _=>FP.add .ieeeValue a
      (unnormalized rest (some .fp32) positiveInfinity positiveInfinity).f32) zero32=nan32 := by
    rw [(reference_row_words rest (some .fp32)).2.2.1]
    exact constant_nan_denominator 255
  rw [softmaxValue_eval rest source row (fun _=>positiveInfinity) j reads positiveInfinity nan32
      (constant_row_maximum 255 _ (reference_row_words rest (some .fp32)).1
        (reference_row_words rest (some .fp32)).2.1) units]
  rw [(reference_row_words rest (some .fp32)).2.2.1]
  change f32Cell (FP.div .ieeeValue nan32 nan32) = _
  rw [(reference_row_words rest (some .fp32)).2.2.2]

#axiomsClean original_softmax_row

end
end VeriTile.Triton.FP.FA4MLA.Decode
