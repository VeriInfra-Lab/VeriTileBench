import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeySoftmaxGradient

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 12500000

theorem oldMlaKeySoftmaxGradient_first_key_index (q k : Fin 128) :
    oldMlaKeySoftmaxGradientAddress (q.val*128) k.val=q.val*128+k.val := by
  unfold oldMlaKeySoftmaxGradientAddress
  have hq:=q.isLt
  have hk:=k.isLt
  omega

theorem oldMlaKeySoftmaxGradient_weighted_word (rest : Algebra Carrier) (p g : FP.Value .fp32) :
    (profile Bool.true rest).binary (some .fp32) .real .mul (value32 g) (value32 p)=
      value32 (FP.mul .ieeeValue g p) := rfl

def oldMlaKeySoftmaxGradientWeighted (n : Nat) (M : Algebra Carrier) (s : State Carrier) : Values Carrier .real [n,128] :=
  fun i=>M.binary (some .fp32) .real .mul
    (oldMlaKeySoftmaxGradientRows n s "vto_copy_2" i) (oldMlaKeySoftmaxGradientRows n s "vsoftmax" i)

theorem oldMlaKeySoftmaxGradient_raw_view (n : Nat) (M : Algebra Carrier) (s : State Carrier) (j : Fin n) :
    oldMlaKeySoftmaxGradientRaw n M s j =
      M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
        (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress j.val j.val)).read .real)
          (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false (oldMlaKeySoftmaxGradientWeighted n M s) (j,PUnit.unit)))
        ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress j.val j.val)).read .real)) := rfl

theorem oldMlaKeySoftmaxGradient_cast_word (rest : Algebra Carrier) (x : FP.Value .fp32) :
    (profile Bool.true rest).cast (some .fp32) .real .real (value32 x)=value32 x := rfl

attribute [local irreducible] profile oldMlaKeySoftmaxGradientRun oldMlaKeySoftmaxGradientRaw

theorem oldMlaKeySoftmaxGradient_first_key (rest : Algebra Carrier) (s : State Carrier) (q : Fin 128)
    (prob : ∀ k : Fin 128, (s.mem "vsoftmax" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.false q k))
    (grad : ∀ k : Fin 128, (s.mem "vto_copy_2" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.upstreamWord q k)) :
    (oldMlaKeySoftmaxGradientRun 131072 (profile Bool.true rest) s).val.mem "vsoftmax_backward_data" (q.val*128)=
      Cell.mk .real (value32 (if Bool.false=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) := by
  let M := profile Bool.true rest
  let i : Fin 131072 := ⟨q.val*128,by have h:=q.isLt; omega⟩
  let w := oldMlaKeySoftmaxGradientWeighted 131072 M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.false q k)) := by
    unfold w oldMlaKeySoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real)
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real) = _
    rw [oldMlaKeySoftmaxGradient_first_key_index,grad,prob]
    apply oldMlaKeySoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)=
      value32 (KeyGradient.innerWord Bool.false q) := by
    rw [profile_sum Bool.true rest _ Bool.false w i]
    have term (acc : FP.Value .fp32) (k : Fin 128) :
        FP.add .ieeeValue acc (w (i,k,PUnit.unit)).2 =
          FP.add .ieeeValue acc (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
            (KeyGradient.probability32 Bool.false q k)) :=
      congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (each k))
    rw [show (fun acc k=>FP.add .ieeeValue acc ((w (i,k,PUnit.unit)).2)) =
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.false q k))) from funext (fun acc=>funext (term acc))]
    rw [KeyGradient.weighted_sum]
  have address : oldMlaKeySoftmaxGradientAddress i.val i.val=q.val*128 := by
    change oldMlaKeySoftmaxGradientAddress (q.val*128) (q.val*128)=q.val*128
    unfold oldMlaKeySoftmaxGradientAddress
    have h:=q.isLt
    omega
  have raw : oldMlaKeySoftmaxGradientRaw 131072 M s i =
      value32 (KeyGradient.scoreGradWord Bool.false q 0) := by
    rw [oldMlaKeySoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    have g0 : (s.mem "vto_copy_2" (q.val*128)).read .real =
        value32 (KeyGradient.upstreamWord q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using grad 0
    have p0 : (s.mem "vsoftmax" (q.val*128)).read .real =
        value32 (KeyGradient.probability32 Bool.false q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using prob 0
    rw [g0,p0,subtract_word,oldMlaKeySoftmaxGradient_weighted_word,oldMlaKeySoftmaxGradient_cast_word]
    rfl
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (oldMlaKeySoftmaxGradient_cell 131072 M load s i).trans
    (congrArg (Cell.mk .real) (raw.trans (congrArg value32 (KeyGradient.first_key_gradient Bool.false q))))

#axiomsClean oldMlaKeySoftmaxGradient_first_key
end
end VeriTile.Triton.FP.BaddbmmMask
