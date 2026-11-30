import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.FirstRow

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7300000

def exponentRows {n : Nat} (M : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) : Values Carrier .real [n,128] :=
  let maximum := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.true scores
  fun i=>M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub
    (scores i) (maximum (i.1,0,PUnit.unit)))

def normalizedEntry {n : Nat} (M : Algebra Carrier) (scores : Values Carrier .real [n,128])
    (i : Fin n) (selected : Carrier) : Carrier :=
  let maximum := M.reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.false scores
  let total := M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows M scores)
  let num := M.unary (some .fp32) .exp (M.binary (some .fp32) .real .sub selected (maximum (i,PUnit.unit)))
  M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .div num (total (i,PUnit.unit)))

theorem row_maximum {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (scoreAt mla candidate k.val)) :
    ∀ keep : Bool, (profile mla rest).reduceMax (some .fp32) (shape:=[n,128]) 1 keep scores
      (match keep with | Bool.false => (i,PUnit.unit) | Bool.true => (i,(0 : Fin 1),PUnit.unit)) =
      value32 (maxValue mla candidate) := by
  intro keep
  have agreed : value32 ((List.finRange 128).foldl
      (fun acc j=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2) inf32)=
      value32 (maxValue mla candidate) := by
    have row : (fun j : Fin 128=>(scores (i,j,PUnit.unit)).2)=
        (fun j=>scoreAt mla candidate j.val) := funext (fun j=>congrArg Prod.snd (words j))
    rw [show (fun acc (j : Fin 128)=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2)=
        (fun acc j=>FP.MaximumExact.maximumValue acc (scoreAt mla candidate j.val)) by
      funext acc j
      exact congrArg (FP.MaximumExact.maximumValue acc) (congrFun row j)]
    rw [max_word]
  cases keep <;> exact agreed

theorem row_denominator {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (scoreAt mla candidate k.val)) :
    (profile mla rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (profile mla rest) scores)
      (i,PUnit.unit)=value32 (denomWord candidate) := by
  rw [profile_sum mla rest _ Bool.false (exponentRows (profile mla rest) scores) i]
  have entry (j : Fin 128) :
      (exponentRows (profile mla rest) scores (i,j,PUnit.unit)).2=exponentAt candidate j.val := by
    unfold exponentRows
    dsimp only
    rw [words j,row_maximum mla candidate rest scores i words Bool.true,exponent_word]
    rfl
  rw [show (fun acc (j : Fin 128)=>FP.add .ieeeValue acc ((exponentRows (profile mla rest) scores (i,j,PUnit.unit)).2))=
      (fun acc j=>FP.add .ieeeValue acc (exponentAt candidate j.val)) by
    funext acc j
    rw [entry j]]
  rw [denominator_word]

theorem normalized_word {n : Nat} (mla candidate : Bool) (rest : Algebra Carrier)
    (scores : Values Carrier .real [n,128]) (i : Fin n) (k : Fin 128)
    (words : ∀ j : Fin 128, scores (i,j,PUnit.unit)=value32 (scoreAt mla candidate j.val)) :
    normalizedEntry (profile mla rest) scores i (value32 (scoreAt mla candidate k.val)) =
      value32 (FP.div .ieeeValue (exponentAt candidate k.val) (denomWord candidate)) := by
  unfold normalizedEntry
  dsimp only
  rw [row_maximum mla candidate rest scores i words Bool.false,
    row_denominator mla candidate rest scores i words,exponent_word]
  rfl

#axiomsClean normalized_word
end
end VeriTile.Triton.FP.BaddbmmMask
