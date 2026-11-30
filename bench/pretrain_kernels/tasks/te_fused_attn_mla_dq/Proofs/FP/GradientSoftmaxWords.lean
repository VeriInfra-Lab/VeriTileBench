import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientSoftmax
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Softmax
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 19000000

def scoreGradient (candidate : Bool) : FP.Value .fp32 :=
  if candidate then zero32 else nan32

private theorem selected_mul32 (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (selected rest).binary (some .fp32) .real .mul (value32 a) (value32 b)=
      value32 (FP.mul .ieeeValue a b) := rfl
private theorem selected_sub32 (rest : Algebra Carrier) (a b : FP.Value .fp32) :
    (selected rest).binary (some .fp32) .real .sub (value32 a) (value32 b)=
      value32 (FP.sub .ieeeValue a b) := rfl
private theorem selected_cast32 (rest : Algebra Carrier) (a : FP.Value .fp32) :
    (selected rest).cast (some .fp32) .real .real (value32 a)=value32 a := rfl

theorem weighted_gradient_word (candidate : Bool) (row key : Nat) :
    FP.mul .ieeeValue zero32 (blockProbability candidate row key)=scoreGradient candidate := by
  cases candidate
  · exact old_zero_gradient_selected.1
  · exact fp32_probability_zero row key

theorem weighted_gradient_total (candidate : Bool) :
    (List.finRange 128).foldl (fun acc _=>FP.add .ieeeValue acc (scoreGradient candidate)) zero32=
      scoreGradient candidate := by
  cases candidate
  · exact old_row_total
  · apply fold_fixed
    intro k seen
    exact zero_add_zero

theorem score_gradient_word (candidate : Bool) (row key : Nat) :
    FP.mul .ieeeValue (FP.sub .ieeeValue zero32 (scoreGradient candidate))
      (blockProbability candidate row key)=scoreGradient candidate := by
  cases candidate
  · change FP.mul .ieeeValue (FP.sub .ieeeValue zero32 nan32) nan32=nan32
    rw [old_zero_gradient_selected.2.1,old_zero_gradient_selected.2.2]
  · change FP.mul .ieeeValue (FP.sub .ieeeValue zero32 zero32) (causalProbability row key)=zero32
    rw [zero_sub_zero,fp32_probability_zero]

def gradientWeighted (p g : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier) :
    Values Carrier .real [n,128] :=
  fun i=>M.binary (some .fp32) .real .mul (gradientRows n s g i) (gradientRows n s p i)

private theorem gradient_raw_form (p g : RegionName) (n : Nat) (M : Algebra Carrier) (s : State Carrier)
    (j : Fin n) :
    gradientRaw p g n M s j =
      M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
        (M.binary (some .fp32) .real .sub ((s.mem g (gradientAddress j.val j.val)).read .real)
          (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (gradientWeighted p g n M s) (j,PUnit.unit)))
        ((s.mem p (gradientAddress j.val j.val)).read .real)) := rfl

theorem gradient_tile_address (z : Nat) (inBlock : z<16384) (k : Fin 128) :
    gradientAddress z k.val=z/128*128+k.val := by
  have hk:=k.isLt
  unfold gradientAddress
  omega
theorem gradient_point_address (z : Nat) (inBlock : z<16384) : gradientAddress z z=z := by
  unfold gradientAddress
  omega

private theorem gradient_row_slot (out : Nat) (inBlock : out<16384) (k : Fin 128) :
    out/128*128+k.val<16384 := by
  have hk:=k.isLt
  omega

private theorem selected_sum_last {n : Nat} (rest : Algebra Carrier)
    (w : Values Carrier .real [n,128]) (out : Fin n) :
    (selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (out,PUnit.unit) =
      value32 ((List.finRange 128).foldl (fun acc j=>FP.add .ieeeValue acc (w (out,j,PUnit.unit)).2) zero32) := rfl

attribute [local irreducible] gradientRun selected gradientRaw
theorem gradient_block_raw (candidate : Bool) (rest : Algebra Carrier) (p g : RegionName) (n : Nat)
    (s : State Carrier) (out : Fin n) (inBlock : out.val<16384)
    (prob : ∀ i : Fin 16384,
      (s.mem p i.val).read .real=value32 (blockProbability candidate (i.val/128) (i.val%128)))
    (grad : ∀ i : Fin 16384, (s.mem g i.val).read .real=value32 zero32) :
    gradientRaw p g n (selected rest) s out=value32 (scoreGradient candidate) := by
  let M := selected rest
  let w := gradientWeighted p g n M s
  have weighted (j : Fin 128) : w (out,j,PUnit.unit)=value32 (scoreGradient candidate) := by
    change M.binary (some .fp32) .real .mul
      ((s.mem g (gradientAddress out.val j.val)).read .real)
      ((s.mem p (gradientAddress out.val j.val)).read .real)=_
    rw [gradient_tile_address out.val inBlock j]
    let atIndex : Fin 16384 := ⟨out.val/128*128+j.val,gradient_row_slot out.val inBlock j⟩
    have inRow : atIndex.val/128=out.val/128 := by dsimp [atIndex]; have hj:=j.isLt; omega
    have inKey : atIndex.val%128=j.val := by dsimp [atIndex]; have hj:=j.isLt; omega
    have hw := prob atIndex
    rw [inRow,inKey] at hw
    rw [grad atIndex,hw,selected_mul32,weighted_gradient_word]
  have total : M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (out,PUnit.unit)=
      value32 (scoreGradient candidate) := by
    change (selected rest).reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (out,PUnit.unit)=_
    rw [selected_sum_last]
    have same : (fun acc (j : Fin 128)=>FP.add .ieeeValue acc (w (out,j,PUnit.unit)).2)=
        (fun acc _=>FP.add .ieeeValue acc (scoreGradient candidate)) := by
      funext acc j
      rw [weighted]
      rfl
    rw [same,weighted_gradient_total]
  let idx : Fin 16384 := ⟨out.val,inBlock⟩
  rw [gradient_raw_form,gradient_point_address out.val inBlock,total,grad idx,prob idx]
  rw [selected_sub32,selected_mul32,selected_cast32,score_gradient_word]

theorem gradient_block_cell (candidate : Bool) (rest : Algebra Carrier)
    (p g dst : RegionName) (n : Nat) (s : State Carrier) (out : Fin n) (inBlock : out.val<16384)
    (prob : ∀ i : Fin 16384,
      (s.mem p i.val).read .real=value32 (blockProbability candidate (i.val/128) (i.val%128)))
    (grad : ∀ i : Fin 16384, (s.mem g i.val).read .real=value32 zero32) :
    (gradientRun p g dst n (selected rest) s).val.mem dst out.val=Cell.mk .real (value32 (scoreGradient candidate)) := by
  have loads : (selected rest).fp32Load=id := by unfold selected; rfl
  exact (gradient_cell p g dst n (selected rest) loads s out).trans
    (congrArg (Cell.mk .real) (gradient_block_raw candidate rest p g n s out inBlock prob grad))

#axiomsClean gradient_block_raw
#axiomsClean gradient_block_cell
end
end VeriTile.Triton.FP.TEMlaPair.Forward
