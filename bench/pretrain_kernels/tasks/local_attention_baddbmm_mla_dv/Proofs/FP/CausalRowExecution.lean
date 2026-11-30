import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.RowExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000

namespace Causal

theorem row_maximum {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n) (q : Fin 128)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (score mla candidate q k)) :
    ∀ keep : Bool, (profile mla rest).reduceMax (some .fp32) (shape:=[n,128]) 1 keep scores
      (match keep with | Bool.false => (i,PUnit.unit) | Bool.true => (i,(0 : Fin 1),PUnit.unit)) =
      value32 (maximum mla candidate q) := by
  intro keep
  have agreed : value32 ((List.finRange 128).foldl
      (fun acc j=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2) inf32)=
      value32 (maximum mla candidate q) := by
    have row : (fun j : Fin 128=>(scores (i,j,PUnit.unit)).2)=
        (fun j=>score mla candidate q j) := funext (fun j=>congrArg Prod.snd (words j))
    rw [show (fun acc (j : Fin 128)=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2)=
        (fun acc j=>FP.MaximumExact.maximumValue acc (score mla candidate q j)) by
      funext acc j
      exact congrArg (FP.MaximumExact.maximumValue acc) (congrFun row j)]
    rw [max_word]
  cases keep <;> exact agreed

theorem row_denominator {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n) (q : Fin 128)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (score mla candidate q k)) :
    (profile mla rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (profile mla rest) scores)
      (i,PUnit.unit)=value32 (countWord (count candidate q)) := by
  rw [profile_sum mla rest _ Bool.false (exponentRows (profile mla rest) scores) i]
  have entry (j : Fin 128) :
      (exponentRows (profile mla rest) scores (i,j,PUnit.unit)).2=exponent candidate q j := by
    unfold exponentRows
    dsimp only
    rw [words j,row_maximum mla candidate rest scores i q words Bool.true,exponent_word]
    rfl
  rw [show (fun acc (j : Fin 128)=>FP.add .ieeeValue acc ((exponentRows (profile mla rest) scores (i,j,PUnit.unit)).2))=
      (fun acc j=>FP.add .ieeeValue acc (exponent candidate q j)) by
    funext acc j
    rw [entry j]]
  rw [denominator_word]

theorem normalized_word {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n) (q : Fin 128) (k : Fin 128)
    (words : ∀ j : Fin 128, scores (i,j,PUnit.unit)=value32 (score mla candidate q j)) :
    normalizedEntry (profile mla rest) scores i (value32 (score mla candidate q k)) =
      value32 (FP.div .ieeeValue (exponent candidate q k) (countWord (count candidate q))) := by
  unfold normalizedEntry
  dsimp only
  rw [row_maximum mla candidate rest scores i q words Bool.false,
    row_denominator mla candidate rest scores i q words,exponent_word]
  rfl

#axiomsClean normalized_word
end Causal
end
end VeriTile.Triton.FP.BaddbmmMask
