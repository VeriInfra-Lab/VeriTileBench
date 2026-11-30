import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeySoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyScoreGradScaleWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyMaskGradientWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 13000000

attribute [local irreducible] profile oldMlaKeyScoreGradWidenRun newMlaKeyScoreGradWidenRun oldMlaKeySoftmaxGradientRun newMlaKeySoftmaxGradientRun oldMlaKeyScoreGradRoundRun oldMlaKeyScoreGradScaleRun newMlaKeyScoreGradRoundRun newMlaKeyMaskGradientRun oldMlaKeySoftmaxGradientRaw newMlaKeySoftmaxGradientRaw

theorem oldMlaKeyScoreGradWiden_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
    (x : FP.Value .bf16) (input : (s.mem "vbmm_2" (q.val*128+j.val)).read .bf16=value16 x) :
    (oldMlaKeyScoreGradWidenRun n Bool.true rest s).val.mem "vto_copy_2" (q.val*128+j.val) =
      Cell.mk .real (value32 (FP.cast .fp32 .ieeeValue x)) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := oldMlaKeyScoreGradWiden_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (exact_widenBF rest x))

#axiomsClean oldMlaKeyScoreGradWiden_word_at

theorem newMlaKeyScoreGradWiden_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
    (x : FP.Value .bf16) (input : (s.mem "candidate_vbmm_1" (q.val*128+j.val)).read .bf16=value16 x) :
    (newMlaKeyScoreGradWidenRun n Bool.true rest s).val.mem "candidate_vto_copy_2" (q.val*128+j.val) =
      Cell.mk .real (value32 (FP.cast .fp32 .ieeeValue x)) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := newMlaKeyScoreGradWiden_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (exact_widenBF rest x))

#axiomsClean newMlaKeyScoreGradWiden_word_at

theorem oldMlaKeySoftmaxGradient_first_key_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q : Fin 128) (inside : q.val * 128 < n)
    (prob : ∀ k : Fin 128, (s.mem "vsoftmax" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.false q k))
    (grad : ∀ k : Fin 128, (s.mem "vto_copy_2" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.upstreamWord q k)) :
    (oldMlaKeySoftmaxGradientRun n (profile Bool.true rest) s).val.mem "vsoftmax_backward_data" (q.val*128)=
      Cell.mk .real (value32 (if Bool.false=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) := by
  let M := profile Bool.true rest
  let i : Fin n := ⟨q.val*128,inside⟩
  let w := oldMlaKeySoftmaxGradientWeighted n M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.false q k)) := by
    unfold w oldMlaKeySoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real)
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real) = _
    rw [oldMlaKeySoftmaxGradient_first_key_index,grad,prob]
    apply oldMlaKeySoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)=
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
  have raw : oldMlaKeySoftmaxGradientRaw n M s i =
      value32 (KeyGradient.scoreGradWord Bool.false q 0) := by
    rw [oldMlaKeySoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "vto_copy_2" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "vsoftmax" (oldMlaKeySoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    have g0 : (s.mem "vto_copy_2" (q.val*128)).read .real =
        value32 (KeyGradient.upstreamWord q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using grad 0
    have p0 : (s.mem "vsoftmax" (q.val*128)).read .real =
        value32 (KeyGradient.probability32 Bool.false q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using prob 0
    rw [g0,p0,subtract_word,oldMlaKeySoftmaxGradient_weighted_word,oldMlaKeySoftmaxGradient_cast_word]
    rfl
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (oldMlaKeySoftmaxGradient_cell n M load s i).trans
    (congrArg (Cell.mk .real) (raw.trans (congrArg value32 (KeyGradient.first_key_gradient Bool.false q))))

#axiomsClean oldMlaKeySoftmaxGradient_first_key_at

theorem newMlaKeySoftmaxGradient_first_key_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q : Fin 128) (inside : q.val * 128 < n)
    (prob : ∀ k : Fin 128, (s.mem "candidate_vsoftmax" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.probability32 Bool.true q k))
    (grad : ∀ k : Fin 128, (s.mem "candidate_vto_copy_2" (q.val*128+k.val)).read .real=
      value32 (KeyGradient.upstreamWord q k)) :
    (newMlaKeySoftmaxGradientRun n (profile Bool.true rest) s).val.mem "candidate_vsoftmax_backward_data" (q.val*128)=
      Cell.mk .real (value32 (if Bool.true=Bool.false ∧ q.val=1 then KeyGradient.quarter else zero32)) := by
  let M := profile Bool.true rest
  let i : Fin n := ⟨q.val*128,inside⟩
  let w := newMlaKeySoftmaxGradientWeighted n M s
  have each (k : Fin 128) :
      w (i,k,PUnit.unit) = value32 (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.true q k)) := by
    unfold w newMlaKeySoftmaxGradientWeighted
    change M.binary (some .fp32) .real .mul
      ((s.mem "candidate_vto_copy_2" (newMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real)
      ((s.mem "candidate_vsoftmax" (newMlaKeySoftmaxGradientAddress (q.val*128) k.val)).read .real) = _
    rw [newMlaKeySoftmaxGradient_first_key_index,grad,prob]
    apply newMlaKeySoftmaxGradient_weighted_word
  have sum : M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)=
      value32 (KeyGradient.innerWord Bool.true q) := by
    rw [profile_sum Bool.true rest _ Bool.false w i]
    have term (acc : FP.Value .fp32) (k : Fin 128) :
        FP.add .ieeeValue acc (w (i,k,PUnit.unit)).2 =
          FP.add .ieeeValue acc (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
            (KeyGradient.probability32 Bool.true q k)) :=
      congrArg (FP.add .ieeeValue acc) (congrArg Prod.snd (each k))
    rw [show (fun acc k=>FP.add .ieeeValue acc ((w (i,k,PUnit.unit)).2)) =
      (fun acc k=>FP.add .ieeeValue acc (FP.mul .ieeeValue (KeyGradient.upstreamWord q k)
        (KeyGradient.probability32 Bool.true q k))) from funext (fun acc=>funext (term acc))]
    rw [KeyGradient.weighted_sum]
  have address : newMlaKeySoftmaxGradientAddress i.val i.val=q.val*128 := by
    change newMlaKeySoftmaxGradientAddress (q.val*128) (q.val*128)=q.val*128
    unfold newMlaKeySoftmaxGradientAddress
    have h:=q.isLt
    omega
  have raw : newMlaKeySoftmaxGradientRaw n M s i =
      value32 (KeyGradient.scoreGradWord Bool.true q 0) := by
    rw [newMlaKeySoftmaxGradient_raw_view]
    change M.cast (some .fp32) .real .real (M.binary (some .fp32) .real .mul
      (M.binary (some .fp32) .real .sub ((s.mem "candidate_vto_copy_2" (newMlaKeySoftmaxGradientAddress i.val i.val)).read .real)
        (M.reduceSum (some .fp32) (shape:=[n,128]) 1 Bool.false w (i,PUnit.unit)))
      ((s.mem "candidate_vsoftmax" (newMlaKeySoftmaxGradientAddress i.val i.val)).read .real)) = _
    rw [sum,address]
    have g0 : (s.mem "candidate_vto_copy_2" (q.val*128)).read .real =
        value32 (KeyGradient.upstreamWord q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using grad 0
    have p0 : (s.mem "candidate_vsoftmax" (q.val*128)).read .real =
        value32 (KeyGradient.probability32 Bool.true q 0) := by simpa only [Fin.val_zero,Nat.add_zero] using prob 0
    rw [g0,p0,subtract_word,newMlaKeySoftmaxGradient_weighted_word,newMlaKeySoftmaxGradient_cast_word]
    rfl
  have load : M.fp32Load=id := by unfold M profile; rfl
  exact (newMlaKeySoftmaxGradient_cell n M load s i).trans
    (congrArg (Cell.mk .real) (raw.trans (congrArg value32 (KeyGradient.first_key_gradient Bool.true q))))

#axiomsClean newMlaKeySoftmaxGradient_first_key_at

theorem oldMlaKeyScoreGradRound_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
    (x : FP.Value .fp32) (input : (s.mem "vsoftmax_backward_data" (q.val*128+j.val)).read .real=value32 x) :
    (oldMlaKeyScoreGradRoundRun n Bool.true rest s).val.mem "vto_copy_3" (q.val*128+j.val) =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue x)) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := oldMlaKeyScoreGradRound_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_narrowBF rest x))

#axiomsClean oldMlaKeyScoreGradRound_word_at

theorem oldMlaKeyScoreGradScale_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
    (x : FP.Value .bf16) (input : (s.mem "vto_copy_3" (q.val*128+j.val)).read .bf16=value16 x) :
    (oldMlaKeyScoreGradScaleRun n Bool.true rest s).val.mem "vmul_1" (q.val*128+j.val) =
      Cell.mk .bf16 (value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.true)))) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := oldMlaKeyScoreGradScale_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_keyScale rest x))

#axiomsClean oldMlaKeyScoreGradScale_word_at

theorem newMlaKeyScoreGradRound_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
    (x : FP.Value .fp32) (input : (s.mem "candidate_vmasked_fill_1" (q.val*128+j.val)).read .real=value32 x) :
    (newMlaKeyScoreGradRoundRun n Bool.true rest s).val.mem "candidate_vto_copy_3" (q.val*128+j.val) =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue x)) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := newMlaKeyScoreGradRound_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_narrowBF rest x))

#axiomsClean newMlaKeyScoreGradRound_word_at

theorem newMlaKeyMaskGradient_word_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128) (inside : q.val * 128 + j.val < n)
     (input : (s.mem "candidate_vsoftmax_backward_data" (q.val*128+j.val)).read .real=value32 zero32) :
    (newMlaKeyMaskGradientRun n Bool.true rest s).val.mem "candidate_vmasked_fill_1" (q.val*128+j.val) =
      Cell.mk .real (value32 (zero32)) := by
  let atOut : Fin n := ⟨q.val*128+j.val,inside⟩
  have cell := newMlaKeyMaskGradient_cell n Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (exact_zeroMask rest _))

#axiomsClean newMlaKeyMaskGradient_word_at

end
end VeriTile.Triton.FP.BaddbmmMask
