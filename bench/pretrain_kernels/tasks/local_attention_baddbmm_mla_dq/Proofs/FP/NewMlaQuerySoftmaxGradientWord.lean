import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.QueryGradientWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23500
set_option maxHeartbeats 12500000

theorem newMlaQuerySoftmaxGradient_query_index (q col k : Fin 128) :
    newMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val=q.val*128+k.val := by
  unfold newMlaKeySoftmaxGradientAddress
  have hq:=q.isLt
  have hc:=col.isLt
  have hk:=k.isLt
  omega

attribute [local irreducible] profile newMlaKeySoftmaxGradientRun newMlaKeySoftmaxGradientRaw

theorem newMlaQuerySoftmaxGradient_row_word (rest : Algebra Carrier) (s : State Carrier) (q col : Fin 128)
    (prob : ∀ k : Fin 128, (s.mem "candidate_vsoftmax" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.true q k))
    (grad : ∀ k : Fin 128, (s.mem "candidate_vto_copy_2" (q.val*128+k.val)).read .real=
      value32 (QueryGradient.upstreamWord q k)) :
    (newMlaKeySoftmaxGradientRun 131072 (profile Bool.true rest) s).val.mem "candidate_vsoftmax_backward_data" (q.val*128+col.val)=
      Cell.mk .real (value32 (QueryGradient.scoreGradWord Bool.true q col)) := by
  let M := profile Bool.true rest
  let i : Fin 131072 := ⟨q.val*128+col.val,by have h:=q.isLt; have hc:=col.isLt; omega⟩
  let w := newMlaKeySoftmaxGradientWeighted 131072 M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.true q k)) := by
    unfold w newMlaKeySoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "candidate_vto_copy_2" (newMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val)).read .real)
      ((s.mem "candidate_vsoftmax" (newMlaKeySoftmaxGradientAddress (q.val*128+col.val) k.val)).read .real) = _
    rw [newMlaQuerySoftmaxGradient_query_index,grad,prob]
    apply newMlaKeySoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)=
      value32 (QueryGradient.innerWord Bool.true q) := by
    rw [profile_sum Bool.true rest _ Bool.false w i]
    have term (acc : FP.Value .fp32) (k : Fin 128) :
        FP.add .ieeeValue acc (w (i,k,PUnit.unit)).2 =
          FP.add .ieeeValue acc (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
            (KeyGradient.probability32 Bool.true q k)) :=
      congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (each k))
    rw [show (fun acc k=>FP.add .ieeeValue acc ((w (i,k,PUnit.unit)).2)) =
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (QueryGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.true q k))) from funext (fun acc=>funext (term acc))]
    simpa only [KeyGradient.probability32,QueryGradient.probability32] using
      congrArg value32 (QueryGradient.weighted_sum Bool.true q)
  have address : newMlaKeySoftmaxGradientAddress i.val i.val=q.val*128+col.val := by
    change newMlaKeySoftmaxGradientAddress (q.val*128+col.val) (q.val*128+col.val)=q.val*128+col.val
    unfold newMlaKeySoftmaxGradientAddress
    have h:=q.isLt
    have hc:=col.isLt
    omega
  have raw : newMlaKeySoftmaxGradientRaw 131072 M s i =
      value32 (QueryGradient.scoreGradWord Bool.true q col) := by
    rw [newMlaKeySoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "candidate_vto_copy_2" (newMlaKeySoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[131072,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "candidate_vsoftmax" (newMlaKeySoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    rw [grad col,prob col,subtract_word,newMlaKeySoftmaxGradient_weighted_word,newMlaKeySoftmaxGradient_cast_word]
    rfl
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (newMlaKeySoftmaxGradient_cell 131072 M load s i).trans
    (congrArg (Cell.mk .real) raw)

#axiomsClean newMlaQuerySoftmaxGradient_row_word
end
end VeriTile.Triton.FP.BaddbmmMask
