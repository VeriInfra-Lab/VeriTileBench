import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryGradientWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 12500000

theorem oldMlaQuerySoftmaxGradient_query_index (q col k : Fin 128) :
    oldMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val=q.val*128+k.val := by
  unfold oldMlaKeySoftmaxGradientAddress
  have hq:=q.isLt
  have hc:=col.isLt
  have hk:=k.isLt
  omega

attribute [local irreducible] profile oldMlaKeySoftmaxGradientRun oldMlaKeySoftmaxGradientRaw

theorem oldMlaQuerySoftmaxGradient_row_word (rest : Algebra Carrier) (s : State Carrier) (q col : Fin 128)
    (prob : ∀ k : Fin 128, (s.mem "vsoftmax" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.false q k))
    (grad : ∀ k : Fin 128, (s.mem "vto_copy_2" (q.val*128+k.val)).read .real=
      value32 (QueryGradient.upstreamWord q k)) :
    (oldMlaKeySoftmaxGradientRun 131072 (profile Bool.true rest) s).val.mem "vsoftmax_backward_data" (q.val*128+col.val)=
      Cell.mk .real (value32 (QueryGradient.scoreGradWord Bool.false q col)) := by
  let M := profile Bool.true rest
  let i : Fin 131072 := ⟨q.val*128+col.val,by have h:=q.isLt; have hc:=col.isLt; omega⟩
  let w := oldMlaKeySoftmaxGradientWeighted 131072 M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.false q k)) := by
    unfold w oldMlaKeySoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val)).read .real)
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val)).read .real) = _
    rw [oldMlaQuerySoftmaxGradient_query_index,grad,prob]
    apply oldMlaKeySoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)=
      value32 (QueryGradient.innerWord Bool.false q) := by
    rw [profile_sum Bool.true rest _ Bool.false w i]
    have term (acc : FP.Value .fp32) (k : Fin 128) :
        FP.add .ieeeValue acc (w (i,k,PUnit.unit)).2 =
          FP.add .ieeeValue acc (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
            (KeyGradient.probability32 Bool.false q k)) :=
      congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (each k))
    rw [show (fun acc k=>FP.add .ieeeValue acc ((w (i,k,PUnit.unit)).2)) =
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.false q k))) from funext (fun acc=>funext (term acc))]
    simpa only [KeyGradient.probability32,QueryGradient.probability32] using
      congrArg value32 (QueryGradient.weighted_sum Bool.false q)
  have address : oldMlaKeySoftmaxGradientAddress i.val i.val=q.val*128+col.val := by
    change oldMlaKeySoftmaxGradientAddress (q.val*128+col.val) (q.val*128+col.val)=q.val*128+col.val
    unfold oldMlaKeySoftmaxGradientAddress
    have h:=q.isLt
    have hc:=col.isLt
    omega
  have raw : oldMlaKeySoftmaxGradientRaw 131072 M s i =
      value32 (QueryGradient.scoreGradWord Bool.false q col) := by
    rw [oldMlaKeySoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    rw [grad col,prob col,subtract_word,oldMlaKeySoftmaxGradient_weighted_word,oldMlaKeySoftmaxGradient_cast_word]
    rfl
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (oldMlaKeySoftmaxGradient_cell 131072 M load s i).trans
    (congrArg (Cell.mk .real) raw)

#axiomsClean oldMlaQuerySoftmaxGradient_row_word
end
end VeriTile.Triton.FP.BaddbmmMask
