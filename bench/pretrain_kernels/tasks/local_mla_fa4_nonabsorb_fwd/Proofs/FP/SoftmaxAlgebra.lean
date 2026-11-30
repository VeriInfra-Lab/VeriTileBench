import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Rows

namespace VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity nan32 maximum32
  unnormalized softmaxValue softmaxValue_eval foldl_trigger)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def wideFirstRow (j : Fin 128) : FP.Value .fp32 :=
  if j.val=0 then scaledScore else negativeInfinity

def firstProbability (j : Fin 128) : FP.Value .fp32 :=
  if j.val=0 then one32 else zero32

theorem old_peak :
    (List.finRange 128).foldl (fun a _=>maximum32 a positiveInfinity) negativeInfinity =
      positiveInfinity :=
  FA4MLA.Decode.constant_row_maximum 127 positiveInfinity (by decide +kernel) (by decide +kernel)

theorem new_peak :
    (List.finRange 128).foldl (fun a j=>maximum32 a (wideFirstRow j)) negativeInfinity =
      scaledScore := by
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
    change maximum32 negativeInfinity scaledScore=scaledScore
    decide +kernel
  · intro j _ diff
    have nz : j.val≠0 := fun equal=>diff (Fin.ext equal)
    rw [wideFirstRow,if_neg nz]
    decide +kernel

theorem old_exp (rest : Algebra Word) (p : Option ComputeDType) :
    unnormalized (elementary (witnessRest rest)) p positiveInfinity positiveInfinity=store32 nan32 := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue positiveInfinity positiveInfinity))=_
  rw [attention_scores.2.2.2.2.2.1]
  exact (exact_exps rest p).2.2

theorem new_exp (rest : Algebra Word) (p : Option ComputeDType) (j : Fin 128) :
    unnormalized (elementary (witnessRest rest)) p (wideFirstRow j) scaledScore =
      store32 (firstProbability j) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (wideFirstRow j) scaledScore))=_
  unfold wideFirstRow firstProbability
  by_cases atZero : j.val=0
  · rw [if_pos atZero,if_pos atZero,attention_scores.2.2.2.2.2.2.1]
    exact (exact_exps rest p).1
  · rw [if_neg atZero,if_neg atZero,attention_scores.2.2.2.2.2.2.2.1]
    exact (exact_exps rest p).2.1

theorem old_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a _=>FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p positiveInfinity positiveInfinity).f32)
      zero32=nan32 := by
  simp only [old_exp,store32]
  exact FA4MLA.Decode.constant_nan_denominator 127

theorem new_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a j=>FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (wideFirstRow j) scaledScore).f32)
      zero32=one32 := by
  simp only [new_exp,store32]
  apply one_product (by decide : 0<128)
  · rfl
  · intro l nz
    simp [firstProbability,nz]
  · decide +kernel
  · decide +kernel

theorem old_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,128])
    (row : Fin rows) (j : Fin 128)
    (reads : ∀ l : Fin 128, src (row,l,PUnit.unit)=store32 positiveInfinity) :
    softmaxValue (elementary (witnessRest rest)) src row (store32 positiveInfinity) = store32 nan32 := by
  have result := softmaxValue_eval (elementary (witnessRest rest)) src row
    (fun _=>positiveInfinity) j reads positiveInfinity nan32 old_peak (old_denominator rest _)
  rw [result,old_exp]
  exact congrArg store32 nan_propagation.2.2.1

theorem new_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,128])
    (row : Fin rows) (j : Fin 128)
    (reads : ∀ l : Fin 128, src (row,l,PUnit.unit)=store32 (wideFirstRow l)) :
    softmaxValue (elementary (witnessRest rest)) src row (store32 (wideFirstRow j)) =
      store32 (firstProbability j) := by
  rw [softmaxValue_eval (elementary (witnessRest rest)) src row wideFirstRow j reads
    scaledScore one32 new_peak (new_denominator rest _),new_exp]
  unfold firstProbability
  by_cases atZero : j.val=0
  · rw [if_pos atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.2
  · rw [if_neg atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.1

theorem first_row_logits (g : Fin 8) (j : Fin 128) :
    newCausalWord (g.val*16384+j.val)=wideFirstRow j := by
  have row : (g.val*16384+j.val)/128%128=0 := by omega
  have lane : (g.val*16384+j.val)%128=j.val := by omega
  unfold newCausalWord causalOff wideFirstRow
  rw [row,lane]
  by_cases h : j.val=0
  · simp [h]
  · have p : (0 : Int)<(j.val : Int) := by omega
    rw [show decide (((0 : Nat) : Int)<(j.val : Int))=Bool.true from decide_eq_true p,if_neg h]
    rfl

#axiomsClean old_peak
#axiomsClean new_peak
#axiomsClean old_exp
#axiomsClean new_exp
#axiomsClean old_denominator
#axiomsClean new_denominator
#axiomsClean old_probability
#axiomsClean new_probability
#axiomsClean first_row_logits
end
end VeriTile.Triton.FP.NonAbsorbWideScore
