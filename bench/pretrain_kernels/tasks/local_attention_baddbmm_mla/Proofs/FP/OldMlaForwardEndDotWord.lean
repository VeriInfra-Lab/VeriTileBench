import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardEndDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ForwardInputs

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

theorem oldMlaForwardEndDot_first_a (k : Fin 128) :
    oldMlaForwardEndDotAddrA 0 0 k.val=k.val := by
  have hk := k.isLt
  unfold oldMlaForwardEndDotAddrA
  omega

theorem oldMlaForwardEndDot_first_b : ∀ k : Fin 128,
    oldMlaForwardEndDotAddrBLayout.values (addressRegisters "r8_group" 0) (k,0,PUnit.unit)=
      k.val*128 := by
  decide +kernel

theorem oldMlaForwardEndDot_word (rest : Algebra Carrier) (s : State Carrier)
    (prob : ∀ k : Fin 128, (s.mem "vto_copy_1" k.val).read .bf16=value16 (probabilityAt Bool.false k.val))
    (value : ∀ i : Nat, (s.mem "input2" i).read .bf16=value16 (valueInput i)) :
    oldMlaForwardEndDotMatrix Bool.true rest s 0 (0,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let a := oldMlaForwardEndDotInputA s 0
  let b := oldMlaForwardEndDotInputB s 0
  have aw (k : Fin 128) : a (0,k,PUnit.unit) = value16 (probabilityAt Bool.false k.val) := by
    change (s.mem "vto_copy_1" (oldMlaForwardEndDotAddrA 0 0 k.val)).read .bf16=_
    rw [oldMlaForwardEndDot_first_a]
    exact prob k
  have bw (k : Fin 128) : b (k,0,PUnit.unit) = value16 (if k.val=0 then one16 else zero16) := by
    change (s.mem "input2" (oldMlaForwardEndDotAddrBLayout.values (addressRegisters "r8_group" 0)
      (k,0,PUnit.unit))).read .bf16=_
    rw [oldMlaForwardEndDot_first_b,value]
    simp only [valueInput,Nat.mul_eq_zero,show (128:Nat)≠0 by decide,or_false]
  have wr := ordered_words rest a b (0 : Fin 128) (0 : Fin 128)
    (fun j=>probabilityAt Bool.false j.val)
    (fun j=>if j.val=0 then one16 else zero16) aw bw
  have dot : oracle rest 128 128 128 a b (0,0,PUnit.unit)=
      value32 (if Bool.false then zero32 else one32) :=
    wr.trans (congrArg value32 (projected_dot Bool.false))
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 128 128 128 a b (0,0,PUnit.unit)))=_
  rw [dot]
  have round : FP.cast .bf16 .ieeeValue (if Bool.false then zero32 else one32)=
      resultWord Bool.false := by decide +kernel
  exact congrArg (Cell.mk .bf16) (congrArg value16 round)

#axiomsClean oldMlaForwardEndDot_first_b
#axiomsClean oldMlaForwardEndDot_word
end
end VeriTile.Triton.FP.BaddbmmMask
