import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.OutputDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.FirstAttentionWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32 reduceMax reduceSum reduceIndex)
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph (cast_same)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 14000000
attribute [local irreducible] List.finRange TileShape.allIndices

section Softmax
open VeriTile.Triton.FP.FA4MLA

def softmaxValue (rest : Algebra Word) (source : Values Word .real [rows,128])
    (row : Fin rows) (selected : Word) : Word :=
  let p := some ComputeDType.fp32
  let M := model rest
  M.cast p .real .real (M.binary p .real .div
    (M.unary p .exp (M.binary p .real .sub selected (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
    (M.reduceSum p 1 Bool.false
      (M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
        (M.reduceMax p 1 Bool.true source)) (row,PUnit.unit)))

theorem softmaxValue_eval (rest : Algebra Word) {rows : Nat} (source : Values Word .real [rows,128])
    (row : Fin rows) (logits : Fin 128→FP.Value .fp32) (chosen : Fin 128)
    (reads : ∀ j : Fin 128, source (row,j,PUnit.unit)=store32 (logits j))
    (peak denominator : FP.Value .fp32)
    (maxima : (List.finRange 128).foldl (fun acc j=>maximum32 acc (logits j)) negativeInfinity=peak)
    (sum : (List.finRange 128).foldl (fun acc j=>FP.add .ieeeValue acc
      (unnormalized rest (some .fp32) (logits j) peak).f32) zero32=denominator) :
    softmaxValue rest source row (store32 (logits chosen)) =
      store32 (FP.div .ieeeValue (unnormalized rest (some .fp32) (logits chosen) peak).f32 denominator) := by
  let p := some ComputeDType.fp32
  let M := model rest
  have maximum_read :
      (List.finRange 128).foldl (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32)
        negativeInfinity=peak := by
    simpa only [reads,store32] using maxima
  have flat : M.reduceMax p 1 Bool.false source (row,PUnit.unit)=store32 peak := by
    change store32 ((List.finRange 128).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  have kept : M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)=store32 peak := by
    change store32 ((List.finRange 128).foldl
      (fun acc j=>maximum32 acc (source (row,j,PUnit.unit)).f32) negativeInfinity)=store32 peak
    exact congrArg store32 maximum_read
  let weights : Values Word .real [rows,128] :=
    M.unary p .exp ∘ bop (M.binary p .real .sub) (.consSame (.consR .nil)) source
      (M.reduceMax p 1 Bool.true source)
  have weight (j : Fin 128) : weights (row,j,PUnit.unit)=unnormalized rest p (logits j) peak := by
    change M.unary p .exp (M.binary p .real .sub (source (row,j,PUnit.unit))
      (M.reduceMax p 1 Bool.true source (row,(0:Fin 1),PUnit.unit)))=_
    rw [reads,kept]
    rfl
  have total : M.reduceSum p 1 Bool.false weights (row,PUnit.unit)=store32 denominator := by
    change store32 ((List.finRange 128).foldl
      (fun acc j=>FP.add .ieeeValue acc (weights (row,j,PUnit.unit)).f32) zero32)=_
    simp only [weight]
    exact congrArg store32 sum
  unfold softmaxValue
  change M.cast p .real .real
    (M.binary p .real .div (M.unary p .exp (M.binary p .real .sub
      (store32 (logits chosen)) (M.reduceMax p 1 Bool.false source (row,PUnit.unit))))
      (M.reduceSum p 1 Bool.false weights (row,PUnit.unit))) = _
  rw [flat,total]
  rfl


end Softmax

open VeriTile.Triton.FP.FA4MLA
  (negativeInfinity maximum32 unnormalized foldl_trigger)
open VeriTile.Triton.FP.NonAbsorbWideScore
  (elementary witnessRest model attention_scores exact_exps one_product)

def wideFirstRow (j : Fin 128) : FP.Value .fp32 :=
  if j.val=0 then FP.NonAbsorbWideScore.scaledScore else negativeInfinity

def firstProbability (j : Fin 128) : FP.Value .fp32 :=
  if j.val=0 then one32 else zero32

theorem new_peak :
    (List.finRange 128).foldl (fun a j=>maximum32 a (wideFirstRow j)) negativeInfinity =
      FP.NonAbsorbWideScore.scaledScore := by
  apply foldl_trigger _ _ (0 : Fin 128) _ _ (fun a=>a=negativeInfinity)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ diff
    subst a
    have nz : j.val≠0 := fun equal=>diff (Fin.ext equal)
    rw [wideFirstRow,if_neg nz]
    decide +kernel
  · intro a ha
    subst a
    change maximum32 negativeInfinity FP.NonAbsorbWideScore.scaledScore=FP.NonAbsorbWideScore.scaledScore
    decide +kernel
  · intro j _ diff
    have nz : j.val≠0 := fun equal=>diff (Fin.ext equal)
    rw [wideFirstRow,if_neg nz]
    decide +kernel

theorem new_exp (rest : Algebra Word) (p : Option ComputeDType) (j : Fin 128) :
    unnormalized (elementary (witnessRest rest)) p (wideFirstRow j) FP.NonAbsorbWideScore.scaledScore =
      store32 (firstProbability j) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (wideFirstRow j) FP.NonAbsorbWideScore.scaledScore))=_
  unfold wideFirstRow firstProbability
  by_cases atZero : j.val=0
  · rw [if_pos atZero,if_pos atZero,attention_scores.2.2.2.2.2.2.1]
    exact (exact_exps rest p).1
  · rw [if_neg atZero,if_neg atZero,attention_scores.2.2.2.2.2.2.2.1]
    exact (exact_exps rest p).2.1

theorem new_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a j=>FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (wideFirstRow j) FP.NonAbsorbWideScore.scaledScore).f32)
      zero32=one32 := by
  simp only [new_exp,store32]
  apply one_product (by decide : 0<128)
  · rfl
  · intro l nz
    simp [firstProbability,nz]
  · decide +kernel
  · decide +kernel

theorem new_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,128])
    (row : Fin rows) (j : Fin 128)
    (reads : ∀ l : Fin 128, src (row,l,PUnit.unit)=store32 (wideFirstRow l)) :
    softmaxValue (elementary (witnessRest rest)) src row (store32 (wideFirstRow j)) =
      store32 (firstProbability j) := by
  rw [softmaxValue_eval (elementary (witnessRest rest)) src row wideFirstRow j reads
    FP.NonAbsorbWideScore.scaledScore one32 new_peak (new_denominator rest _),new_exp]
  unfold firstProbability
  by_cases atZero : j.val=0
  · rw [if_pos atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.2
  · rw [if_neg atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.1


#axiomsClean softmaxValue_eval
#axiomsClean new_peak
#axiomsClean new_exp
#axiomsClean new_denominator
#axiomsClean new_probability

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_fwd.FirstAttentionWords
