import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientSoftmaxGradient
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradNumerics

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 12500000

theorem oldGradientSoftmaxGradient_weighted_word (rest : Algebra Carrier) (p g : FP.Value .fp32) :
    (profile Bool.false rest).binary (some .fp32) .real .mul (value32 g) (value32 p)=
      value32 (FP.mul .ieeeValue g p) := rfl

def oldGradientSoftmaxGradientWeighted (n : Nat) (M : Algebra Carrier) (s : State Carrier) : Values Carrier .real [n,128] :=
  fun i=>M.binary (some .fp32) .real .mul
    (oldGradientSoftmaxGradientRows n s "vto_copy_2" i) (oldGradientSoftmaxGradientRows n s "vsoftmax" i)

theorem oldGradientSoftmaxGradient_raw_view (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    oldGradientSoftmaxGradientRaw n M s j =
      M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
        (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldGradientSoftmaxGradientAddress j.val j.val)).read .real)
          (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (oldGradientSoftmaxGradientWeighted n M s) (j,PUnit.unit)))
        ((s.mem "vsoftmax" (oldGradientSoftmaxGradientAddress j.val j.val)).read .real)) := rfl

theorem oldGradientSoftmaxGradient_cast_word (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (profile Bool.false rest).cast (some .fp32) .real .real (value32 x)=value32 x := rfl

theorem oldGradientSoftmaxGradient_query_index (g : Fin 32) (q col k : Fin 128) :
    oldGradientSoftmaxGradientAddress (g.val*16384+q.val*128+col.val) k.val=g.val*16384+q.val*128+k.val := by
  unfold oldGradientSoftmaxGradientAddress
  have hg:=g.isLt
  have hq:=q.isLt
  have hc:=col.isLt
  have hk:=k.isLt
  omega

attribute [local irreducible] profile oldGradientSoftmaxGradientRun oldGradientSoftmaxGradientRaw

theorem oldGradientSoftmaxGradient_row_word (n : Nat) (capacity : 524288 ≤ n) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q col : Fin 128)
    (word : Fin 128 → FP.Value .fp32) (inner : FP.Value .fp32)
    (prob : ∀ k : Fin 128, (s.mem "vsoftmax" (g.val*16384+q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.false q k))
    (grad : ∀ k : Fin 128, (s.mem "vto_copy_2" (g.val*16384+q.val*128+k.val)).read .real=
      value32 (word k))
    (sumWord : (List.finRange 128).foldl
        (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (word k)
          (KeyGradient.probability32 Bool.false q k))) zero32=inner) :
    (oldGradientSoftmaxGradientRun n (profile Bool.false rest) s).val.mem "vsoftmax_backward_data" (g.val*16384+q.val*128+col.val)=
      Cell.mk .real (value32 (FP.mul .ieeeValue (FP.sub .ieeeValue (word col) inner) (KeyGradient.probability32 Bool.false q col))) := by
  let M := profile Bool.false rest
  let i : Fin n := ⟨g.val*16384+q.val*128+col.val,by have hg:=g.isLt; have h:=q.isLt; have hc:=col.isLt; omega⟩
  let w := oldGradientSoftmaxGradientWeighted n M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (word k)
        (KeyGradient.probability32 Bool.false q k)) := by
    unfold w oldGradientSoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "vto_copy_2" (oldGradientSoftmaxGradientAddress (g.val*16384+q.val*128+col.val) k.val)).read .real)
      ((s.mem "vsoftmax" (oldGradientSoftmaxGradientAddress (g.val*16384+q.val*128+col.val) k.val)).read .real) = _
    rw [oldGradientSoftmaxGradient_query_index,grad,prob]
    apply oldGradientSoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)=
      value32 (inner) := by
    rw [profile_sum Bool.false rest _ Bool.false w i]
    have term (acc : FP.Value .fp32) (k : Fin 128) :
        FP.add .ieeeValue acc (w (i,k,PUnit.unit)).2 =
          FP.add .ieeeValue acc (FP.mul .ieeeValue (word k)
            (KeyGradient.probability32 Bool.false q k)) :=
      congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (each k))
    rw [show (fun acc k=>FP.add .ieeeValue acc ((w (i,k,PUnit.unit)).2)) =
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (word k)
        (KeyGradient.probability32 Bool.false q k))) from funext (fun acc=>funext (term acc))]
    rw [sumWord]
  have address : oldGradientSoftmaxGradientAddress i.val i.val=g.val*16384+q.val*128+col.val := by
    change oldGradientSoftmaxGradientAddress (g.val*16384+q.val*128+col.val) (g.val*16384+q.val*128+col.val)=g.val*16384+q.val*128+col.val
    unfold oldGradientSoftmaxGradientAddress
    have hg:=g.isLt
    have h:=q.isLt
    have hc:=col.isLt
    omega
  have raw : oldGradientSoftmaxGradientRaw n M s i =
      value32 (FP.mul .ieeeValue (FP.sub .ieeeValue (word col) inner) (KeyGradient.probability32 Bool.false q col)) := by
    rw [oldGradientSoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldGradientSoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "vsoftmax" (oldGradientSoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    rw [grad col,prob col,subtract_word,oldGradientSoftmaxGradient_weighted_word,oldGradientSoftmaxGradient_cast_word]
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (oldGradientSoftmaxGradient_cell n M load s i).trans
    (congrArg (Cell.mk .real) raw)

#axiomsClean oldGradientSoftmaxGradient_row_word
end
end VeriTile.Triton.FP.BaddbmmMask
