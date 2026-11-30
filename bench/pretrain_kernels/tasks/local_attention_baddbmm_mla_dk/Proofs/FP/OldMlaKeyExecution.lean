import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyDerivative
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyKeyGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.OldMlaKeyReturnMap

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14500000

theorem oldMlaKeyKeyGradDot_column (q : Fin 128) :
    oldMlaKeyKeyGradDotAddrB 0 q.val 0=q.val*128 := by
  unfold oldMlaKeyKeyGradDotAddrB
  have h:=q.isLt
  omega

theorem oldMlaKeyKeyGradDot_word (rest : Algebra Carrier) (s : State Carrier)
    (qRead : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform)
    (gradRead : ∀ q : Fin 128, (s.mem "vmul_1" (q.val*128)).read .bf16=
      value16 (KeyGradient.oldScaledColumn q)) :
    oldMlaKeyKeyGradDotMatrix Bool.true rest s 0 (0,0,PUnit.unit)=
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue KeyGradient.oldDotWord)) := by
  let a := oldMlaKeyKeyGradDotInputA s 0
  let b := oldMlaKeyKeyGradDotInputB s 0
  have right (q : Fin 128) : b (q,0,PUnit.unit)=
      value16 (KeyGradient.oldScaledColumn q) := by
    change (s.mem "vmul_1" (oldMlaKeyKeyGradDotAddrB 0 q.val 0)).read .bf16=_
    rw [oldMlaKeyKeyGradDot_column]
    exact gradRead q
  have words := ordered_words rest a b (0 : Fin 192) (0 : Fin 128)
    (fun _=>qUniform) (KeyGradient.oldScaledColumn)
    (fun _=>qRead _) right
  have w := words.trans (congrArg value32 KeyGradient.old_dot)
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 192 128 128 a b (0,0,PUnit.unit)))=_
  change oracle rest 192 128 128 a b (0,0,PUnit.unit)=value32 (KeyGradient.oldDotWord) at w
  rw [w]
  rfl

theorem oldMlaKeyReturn_first (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldMlaKeyReturnRun n Bool.true rest s).val.mem "out" 0 = Cell.mk .bf16 ((s.mem "vbmm_3" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    oldMlaKeyReturn_cell n Bool.true rest s ⟨0,pos⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile oldMlaKeyReturnRun

private theorem runOutput (n : Nat) (pos : 0 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "vbmm_3" 0).read .bf16 =
      value16 (FP.cast .bf16 .ieeeValue KeyGradient.oldDotWord)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaKeyReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue KeyGradient.oldDotWord)) := by
  let next := oldMlaKeyReturnRun n Bool.true rest s
  have safe := oldMlaKeyReturn_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (oldMlaKeyReturn_first n pos rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldMlaKey_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaKeyProgram keyWitnessState t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue KeyGradient.oldDotWord)) := by
  obtain ⟨prepared,pTrace,pWords,frame⟩ :=
    oldMlaKey_gradients rest keyWitnessState key_witness_inputs key_witness_grad
  have query (i : Nat) : (prepared.mem "input0" i).read .bf16=value16 qUniform := by
    rw [frame i]
    exact key_witness_inputs.query i
  obtain ⟨dot,dTrace,_,dWords⟩ := oldMlaKeyKeyGradDot_execution Bool.true rest prepared keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slot := (dWords 0 (by decide) (0,0,PUnit.unit)).trans
    (oldMlaKeyKeyGradDot_word rest prepared query pWords)
  have read : (dot.mem "vbmm_3" 0).read .bf16=value16 (FP.cast .bf16 .ieeeValue KeyGradient.oldDotWord) := by
    simpa only [oldMlaKeyKeyGradDot_offset,Fin.val_zero,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) slot
  obtain ⟨out, outputTrace, word⟩ :=
    runOutput 196608 (by decide) (Nat.le_refl _) rest dot read
  refine ⟨out, ?_, word⟩
  simpa only [oldMlaKeyProgram, oldMlaKeyGradientPrefix, oldMlaKeyProbabilityPrefix,
    oldMlaForwardCausalScorePrefix, oldMlaKeyReturn, List.append_assoc] using
      pTrace.concat (dTrace.concat outputTrace)

#axiomsClean runOutput
#axiomsClean oldMlaKeyKeyGradDot_word
#axiomsClean oldMlaKey_execution
end
end VeriTile.Triton.FP.BaddbmmMask
