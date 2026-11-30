import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Causal
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def blockScore (candidate : Bool) (r k : Nat) : FP.Value .fp32 :=
  if candidate then causalScore r k else positive32

def blockProbability (candidate : Bool) (r k : Nat) : FP.Value .fp32 :=
  if candidate then causalProbability r k else nan32

theorem causal_row_maximum {n : Nat} (rest : Algebra Carrier) (row : Nat)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (causalScore row k.val)) :
    ∀ keep : Bool, (selected rest).reduceMax (some .fp32) (shape:=[n,128]) 1 keep scores
      (match keep with | Bool.false => (i,PUnit.unit) | Bool.true => (i,(0 : Fin 1),PUnit.unit)) =
      value32 score32 := by
  intro keep
  have sameStep : (fun acc (j : Fin 128)=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2)=
      (fun acc j=>FP.MaximumExact.maximumValue acc (causalScore row j.val)) := by
    funext acc j
    rw [words j]
    rfl
  have result : value32 ((List.finRange 128).foldl
      (fun acc j=>FP.MaximumExact.maximumValue acc (scores (i,j,PUnit.unit)).2) inf32)=value32 score32 := by
    rw [sameStep,causal_maximum]
  cases keep <;> exact result

theorem causal_row_denominator {n : Nat} (rest : Algebra Carrier) (row : Nat)
    (scores : Values Carrier .real [n,128]) (i : Fin n)
    (words : ∀ k : Fin 128, scores (i,k,PUnit.unit)=value32 (causalScore row k.val)) :
    (selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (selected rest) scores)
      (i,PUnit.unit)=value32 (countWord (countVisible row)) := by
  change value32 ((List.finRange 128).foldl (fun acc j=>FP.add .ieeeValue acc
    ((exponentRows (selected rest) scores (i,j,PUnit.unit)).2)) zero32)=_
  have entry (j : Fin 128) :
      (exponentRows (selected rest) scores (i,j,PUnit.unit)).2=laneWeight (visible row j.val) := by
    unfold exponentRows
    dsimp only
    rw [words j,causal_row_maximum rest row scores i words Bool.true,causal_exponential]
    rfl
  have sameStep : (fun acc (j : Fin 128)=>FP.add .ieeeValue acc ((exponentRows (selected rest) scores (i,j,PUnit.unit)).2))=
      (fun acc j=>FP.add .ieeeValue acc (laneWeight (visible row j.val))) := by
    funext acc j
    rw [entry j]
  rw [sameStep,causal_total]

private theorem row_slot (z : Fin 16384) (k : Fin 128) : z.val/128*128+k.val<16384 := by
  have hz:=z.isLt
  have hk:=k.isLt
  omega

private theorem division_word (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (selected rest).cast (some .fp32) .real .real
      ((selected rest).binary (some .fp32) .real .div (value32 a) (value32 b)) =
        value32 (FP.div .ieeeValue a b) := rfl

attribute [local irreducible] softmaxRun selected
theorem softmax_block_value (candidate : Bool) (rest : Algebra Carrier) (src : RegionName)
    (n : Nat) (s : State Carrier) (out : Fin n) (within : out.val<16384)
    (words : ∀ j : Fin 16384,
      (s.mem src j.val).read .real=value32 (blockScore candidate (j.val/128) (j.val%128))) :
    softmaxRaw src n (selected rest) s out=
      value32 (blockProbability candidate (out.val/128) (out.val%128)) := by
  let block : Fin 16384 := ⟨out.val,within⟩
  let rows := softmaxRows src n s
  have row (k : Fin 128) : rows (out,k,PUnit.unit)=
      value32 (blockScore candidate (out.val/128) k.val) := by
    change (s.mem src (softmaxTileAddress out.val k.val)).read .real=_
    rw [softmax_first_block_tile out.val within k]
    have h := words ⟨out.val/128*128+k.val,row_slot block k⟩
    change (s.mem src (out.val/128*128+k.val)).read .real=
      value32 (blockScore candidate ((out.val/128*128+k.val)/128) ((out.val/128*128+k.val)%128)) at h
    have q : (out.val/128*128+k.val)/128=out.val/128 := by have hk:=k.isLt; omega
    have r : (out.val/128*128+k.val)%128=k.val := by have hk:=k.isLt; omega
    rwa [q,r] at h
  have own : (s.mem src (softmaxQueryAddress out.val)).read .real=
      value32 (blockScore candidate (out.val/128) (out.val%128)) := by
    rw [softmax_first_block_query _ within]
    exact words block
  unfold softmaxRaw
  change (selected rest).cast (some .fp32) .real .real ((selected rest).binary (some .fp32) .real .div
    ((selected rest).unary (some .fp32) .exp ((selected rest).binary (some .fp32) .real .sub
      ((s.mem src (softmaxQueryAddress out.val)).read .real)
      ((selected rest).reduceMax (some .fp32) (shape:=[n,128]) 1 Bool.false rows (out,PUnit.unit))))
    ((selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (exponentRows (selected rest) rows)
      (out,PUnit.unit))) = _
  rw [own]
  cases candidate
  · rw [row_maximum Bool.false rest rows out row Bool.false,
      row_denominator Bool.false rest rows out row]
    have num := exp_selected rest Bool.false (out.val%128)
    change (selected rest).unary (some .fp32) .exp
      ((selected rest).binary (some .fp32) .real .sub (value32 positive32) (value32 positive32))=value32 nan32 at num
    simp only [blockScore,rowPeak,totalWord,blockProbability,Bool.false_eq_true,if_false,
      num,division_word,div_nan]
  · rw [causal_row_maximum rest (out.val/128) rows out row Bool.false,
      causal_row_denominator rest (out.val/128) rows out row]
    change (selected rest).cast (some .fp32) .real .real
        ((selected rest).binary (some .fp32) .real .div _ _) = _
    simp only [blockScore,blockProbability,if_true,causal_exponential,division_word,causalProbability]

theorem softmax_block_cell (candidate : Bool) (rest : Algebra Carrier) (src dst : RegionName)
    (n : Nat) (s : State Carrier) (out : Fin n) (within : out.val<16384)
    (words : ∀ j : Fin 16384,
      (s.mem src j.val).read .real=value32 (blockScore candidate (j.val/128) (j.val%128))) :
    (softmaxRun src dst n (selected rest) s).val.mem dst out.val=
      Cell.mk .real (value32 (blockProbability candidate (out.val/128) (out.val%128))) := by
  have loads : (selected rest).fp32Load=id := by unfold selected; rfl
  exact (softmax_cell src dst n (selected rest) loads s out).trans
    (congrArg (Cell.mk .real) (softmax_block_value candidate rest src n s out within words))

#axiomsClean softmax_block_value
#axiomsClean softmax_block_cell
end
end VeriTile.Triton.FP.TEMlaPair.Forward
