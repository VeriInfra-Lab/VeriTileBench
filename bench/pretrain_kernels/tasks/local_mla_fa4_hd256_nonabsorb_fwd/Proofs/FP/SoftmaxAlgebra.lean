import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_fwd.Proofs.FP.ScoreArithmetic
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_fa4_mla_decode.Proofs.FP.Rows

namespace VeriTile.Triton.FP.HD256NonAbsorbScore
open NonAbsorbWideScore
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.FA4MLA (positiveInf16 positiveInfinity negativeInfinity nan32 maximum32
  unnormalized softmaxValue softmaxValue_eval foldl_trigger)
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

def wideHDFirstRow (j : Fin 128) : FP.Value .fp32 :=
  if j.val=0 then scaledHDScore else negativeInfinity

theorem hd_peak :
    (List.finRange 128).foldl (fun a j=>maximum32 a (wideHDFirstRow j)) negativeInfinity =
      scaledHDScore := by
  apply foldl_trigger _ _ (0 : Fin 128) _ _ (fun a=>a=negativeInfinity)
  · rfl
  · simp
  · exact List.nodup_finRange _
  · intro a ha j _ diff
    subst a
    have nz : j.val≠0 := fun equal=>diff (Fin.ext equal)
    rw [wideHDFirstRow,if_neg nz]
    decide +kernel
  · intro a ha
    subst a
    change maximum32 negativeInfinity scaledHDScore=scaledHDScore
    decide +kernel
  · intro j _ diff
    have nz : j.val≠0 := fun equal=>diff (Fin.ext equal)
    rw [wideHDFirstRow,if_neg nz]
    decide +kernel

theorem hd_exp (rest : Algebra Word) (p : Option ComputeDType) (j : Fin 128) :
    unnormalized (elementary (witnessRest rest)) p (wideHDFirstRow j) scaledHDScore =
      store32 (firstProbability j) := by
  change (model (witnessRest rest)).unary p .exp
    (store32 (FP.sub .ieeeValue (wideHDFirstRow j) scaledHDScore))=_
  unfold wideHDFirstRow firstProbability
  by_cases atZero : j.val=0
  · have sub : FP.sub .ieeeValue scaledHDScore scaledHDScore = zero32 := by decide +kernel
    rw [if_pos atZero, if_pos atZero, sub]
    exact (exact_exps rest p).1
  · have sub : FP.sub .ieeeValue negativeInfinity scaledHDScore = negativeInfinity := by decide +kernel
    rw [if_neg atZero, if_neg atZero, sub]
    exact (exact_exps rest p).2.1

theorem hd_denominator (rest : Algebra Word) (p : Option ComputeDType) :
    (List.finRange 128).foldl (fun a j=>FP.add .ieeeValue a
      (unnormalized (elementary (witnessRest rest)) p (wideHDFirstRow j) scaledHDScore).f32)
      zero32=one32 := by
  simp only [hd_exp,store32]
  apply one_product (by decide : 0<128)
  · rfl
  · intro l nz
    simp [firstProbability,nz]
  · decide +kernel
  · decide +kernel

theorem hd_probability {rows : Nat} (rest : Algebra Word) (src : Values Word .real [rows,128])
    (row : Fin rows) (j : Fin 128)
    (reads : ∀ l : Fin 128, src (row,l,PUnit.unit)=store32 (wideHDFirstRow l)) :
    softmaxValue (elementary (witnessRest rest)) src row (store32 (wideHDFirstRow j)) =
      store32 (firstProbability j) := by
  rw [softmaxValue_eval (elementary (witnessRest rest)) src row wideHDFirstRow j reads
    scaledHDScore one32 hd_peak (hd_denominator rest _),hd_exp]
  unfold firstProbability
  by_cases atZero : j.val=0
  · rw [if_pos atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.2
  · rw [if_neg atZero]
    exact congrArg store32 attention_scores.2.2.2.2.2.2.2.2.1

theorem hd_first_row_logits (g : Fin 8) (j : Fin 128) :
    newCausalHDWord (g.val*16384+j.val)=wideHDFirstRow j := by
  have row : (g.val*16384+j.val)/128%128=0 := by omega
  have lane : (g.val*16384+j.val)%128=j.val := by omega
  unfold newCausalHDWord causalOff wideHDFirstRow
  rw [row,lane]
  by_cases h : j.val=0
  · simp [h]
  · have p : (0 : Int)<(j.val : Int) := by omega
    rw [show decide (((0 : Nat) : Int)<(j.val : Int))=Bool.true from decide_eq_true p,if_neg h]
    rfl

#axiomsClean hd_peak
#axiomsClean hd_exp
#axiomsClean hd_denominator
#axiomsClean hd_probability
#axiomsClean hd_first_row_logits

end
end VeriTile.Triton.FP.HD256NonAbsorbScore
