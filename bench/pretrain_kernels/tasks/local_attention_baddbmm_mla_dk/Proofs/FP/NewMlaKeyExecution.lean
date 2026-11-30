import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyDerivativeSplit
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyKeyGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyReturnMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyKeyGradScaleWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 14500000

theorem newMlaKeyKeyGradDot_column (q : Fin 128) :
    newMlaKeyKeyGradDotAddrB 0 q.val 0=q.val*128 := by
  unfold newMlaKeyKeyGradDotAddrB
  have h:=q.isLt
  omega

theorem newMlaKeyKeyGradDot_word (rest : Algebra Carrier) (s : State Carrier)
    (qRead : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform)
    (gradRead : ∀ q : Fin 128, (s.mem "candidate_vto_copy_3" (q.val*128)).read .bf16=
      value16 (zero16)) :
    newMlaKeyKeyGradDotMatrix Bool.true rest s 0 (0,0,PUnit.unit)=
      Cell.mk .bf16 (value16 (zero16)) := by
  let a := newMlaKeyKeyGradDotInputA s 0
  let b := newMlaKeyKeyGradDotInputB s 0
  have right (q : Fin 128) : b (q,0,PUnit.unit)=
      value16 (zero16) := by
    change (s.mem "candidate_vto_copy_3" (newMlaKeyKeyGradDotAddrB 0 q.val 0)).read .bf16=_
    rw [newMlaKeyKeyGradDot_column]
    exact gradRead q
  have words := ordered_words rest a b (0 : Fin 192) (0 : Fin 128)
    (fun _=>qUniform) ((fun _=>zero16))
    (fun _=>qRead _) right
  have allZero : wordDot 128 (fun _=>qUniform) (fun _=>zero16)=zero32 := by decide +kernel
  have w := words.trans (congrArg value32 allZero)
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 192 128 128 a b (0,0,PUnit.unit)))=_
  change oracle rest 192 128 128 a b (0,0,PUnit.unit)=value32 (zero32) at w
  rw [w]
  have narrow : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
  exact congrArg (Cell.mk .bf16) (congrArg value16 narrow)

theorem newMlaKeyReturn_first (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (newMlaKeyReturnRun n Bool.true rest s).val.mem "out" 0 = Cell.mk .bf16 ((s.mem "candidate_vmul" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    newMlaKeyReturn_cell n Bool.true rest s ⟨0,pos⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile newMlaKeyReturnRun newMlaKeyKeyGradScaleRun

private theorem runScale (n : Nat) (pos : 0 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (read : (s.mem "candidate_vbmm_2" 0).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyKeyGradScaleWidth n).surfaceBody s t ∧
      (t.mem "candidate_vmul" 0).read .bf16 = value16 zero16 := by
  let next := newMlaKeyKeyGradScaleRun n Bool.true rest s
  have safe := newMlaKeyKeyGradScale_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  have zero : FP.mul .ieeeValue zero16 (FP.cast .bf16 .ieeeValue (scaleWord Bool.true)) =
      zero16 := by decide +kernel
  have cell := read_cell (d := .bf16) (newMlaKeyKeyGradScale_word_at n pos rest s zero16 read)
  exact ⟨next.val, ⟨next.property, safe⟩, cell.trans (congrArg value16 zero)⟩

private theorem runOutput (n : Nat) (pos : 0 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vmul" 0).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaKeyReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 zero16) := by
  let next := newMlaKeyReturnRun n Bool.true rest s
  have safe := newMlaKeyReturn_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (newMlaKeyReturn_first n pos rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem newMlaKey_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaKeyProgram keyWitnessState t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (zero16)) := by
  obtain ⟨prepared,pTrace,pWords,frame⟩ :=
    newMlaKey_gradients rest keyWitnessState key_witness_inputs key_witness_grad
  have query (i : Nat) : (prepared.mem "input0" i).read .bf16=value16 qUniform := by
    rw [frame i]
    exact key_witness_inputs.query i
  obtain ⟨dot,dTrace,_,dWords⟩ := newMlaKeyKeyGradDot_execution Bool.true rest prepared keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slot := (dWords 0 (by decide) (0,0,PUnit.unit)).trans
    (newMlaKeyKeyGradDot_word rest prepared query pWords)
  have read : (dot.mem "candidate_vbmm_2" 0).read .bf16=value16 (zero16) := by
    simpa only [newMlaKeyKeyGradDot_offset,Fin.val_zero,Nat.zero_mul,Nat.zero_add] using read_cell (d:=.bf16) slot
  obtain ⟨scaled, scaleTrace, scaledWord⟩ :=
    runScale 196608 (by decide) (Nat.le_refl _) rest dot read
  obtain ⟨out, outputTrace, word⟩ :=
    runOutput 196608 (by decide) (Nat.le_refl _) rest scaled scaledWord
  refine ⟨out, ?_, word⟩
  simpa only [newMlaKeyProgram, newMlaKeyGradientPrefix, newMlaKeyProbabilityPrefix,
    newMlaForwardCausalScorePrefix, newMlaKeyKeyGradScale, newMlaKeyReturn, List.append_assoc] using
      pTrace.concat (dTrace.concat (scaleTrace.concat outputTrace))

#axiomsClean runScale
#axiomsClean runOutput
#axiomsClean newMlaKeyKeyGradDot_word
#axiomsClean newMlaKey_execution
end
end VeriTile.Triton.FP.BaddbmmMask
