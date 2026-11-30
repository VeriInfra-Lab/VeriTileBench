import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldRegularConvertedGradient
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldKeyKeyGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldKeyReturnMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.KeySumHeads

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem oldKeyKeyGradDot_selected_index (g : Fin 2) (q : Fin 128) :
    oldKeyKeyGradDotAddrB g.val q.val 0=g.val*16384+q.val*128 := by
  have hg:=g.isLt
  have hq:=q.isLt
  unfold oldKeyKeyGradDotAddrB
  omega

theorem oldKeyKeyGradDot_selected_word (rest : Algebra Carrier) (s : State Carrier) (g : Fin 2)
    (original : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform)
    (grad : ∀ q : Fin 128, (s.mem "vmul_1" (g.val*16384+q.val*128)).read .bf16 =
       value16 (if g.val=0 then RegularUniform.keyColumn q else zero16)) :
    oldKeyKeyGradDotMatrix Bool.false rest s g.val (0,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (if g.val=0 then FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord else zero16)) := by
  let a := oldKeyKeyGradDotInputA s g.val
  let b := oldKeyKeyGradDotInputB s g.val
  have right (q : Fin 128) : b (q,0,PUnit.unit)=
      value16 (if g.val=0 then RegularUniform.keyColumn q else zero16) := by
    change (s.mem "vmul_1" (oldKeyKeyGradDotAddrB g.val q.val 0)).read .bf16=_
    rw [oldKeyKeyGradDot_selected_index]
    exact grad q
  have ordered := ordered_words rest a b (0 : Fin 128) (0 : Fin 128) (fun _=>qUniform)
    (fun q=>if g.val=0 then RegularUniform.keyColumn q else zero16)
    (fun _=>original _) right
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16 (oracle rest 128 128 128 a b (0,0,PUnit.unit)))=_
  by_cases h : g.val=0
  · simp only [h,if_true] at ordered ⊢
    have w := ordered.trans (congrArg value32 RegularUniform.key_dot)
    change oracle rest 128 128 128 a b (0,0,PUnit.unit)=value32 RegularUniform.keyDotWord at w
    rw [w]
    rfl
  · simp only [h,if_false] at ordered ⊢
    have dot : wordDot 128 (fun _=>qUniform) (fun _=>zero16)=zero32 := by decide +kernel
    have w := ordered.trans (congrArg value32 dot)
    change oracle rest 128 128 128 a b (0,0,PUnit.unit)=value32 zero32 at w
    rw [w]
    have round : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
    exact congrArg (fun x=>Cell.mk .bf16 (value16 x)) round

attribute [local irreducible] oldKeySumHeadsRun in
theorem oldKeySumHeads_selected (n : Nat) (positive : 0<n) (rest : Algebra Carrier) (s : State Carrier)
    (a b w : FP.Value .bf16)
    (first : (s.mem "vbmm_3" 0).read .bf16=value16 a)
    (second : (s.mem "vbmm_3" 16384).read .bf16=value16 b)
    (result : FP.add .ieeeValue (FP.add .ieeeValue zero16 a) b=w) :
    ((oldKeySumHeadsRun n rest s).val.mem "vsum_1" 0).read .bf16=value16 w := by
  have cell : (oldKeySumHeadsRun n rest s).val.mem "vsum_1" 0 =
      Cell.mk .bf16 (keyHeadsResult "vbmm_3" n s ⟨0,positive⟩) :=
    oldKeySumHeads_cell n rest s ⟨0,positive⟩
  rw [cell,keyHeadsOrigin "vbmm_3" n positive s a b first second,result]
  rfl

theorem oldKeySumHeads_arithmetic :
    FP.add .ieeeValue (FP.add .ieeeValue zero16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) zero16=(FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord) := by decide +kernel

attribute [local irreducible] profile oldKeyReturnRun in
theorem oldKeyReturn_observed (n : Nat) (within : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldKeyReturnRun n Bool.false rest s).val.mem "out" 0 =
      Cell.mk .bf16 ((s.mem "vsum_1" 0).read .bf16) := by
  simpa using oldKeyReturn_cell n Bool.false rest s ⟨0,within⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile oldKeyReturnRun oldKeySumHeadsRun

private theorem runHeads (n : Nat) (pos : 0 < n) (fit : n ≤ 262144) (rest : Algebra Carrier)
    (s : State Carrier)
    (first : (s.mem "vbmm_3" 0).read .bf16 = value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord))
    (second : (s.mem "vbmm_3" 16384).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (regularDerivativeBounds Bool.true)
      (oldKeySumHeadsWidth n).surfaceBody s t ∧
      (t.mem "vsum_1" 0).read .bf16 = value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord) := by
  let next := oldKeySumHeadsRun n rest s
  have safe := oldKeySumHeads_safe n rest s (regularDerivativeBounds Bool.true)
    (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨next.val, ⟨next.property, safe⟩,
    oldKeySumHeads_selected n pos rest s (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord) zero16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)
      first second oldKeySumHeads_arithmetic⟩

private theorem runOutput (n : Nat) (pos : 0 < n) (fit : n ≤ 262144)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "vsum_1" 0).read .bf16 = value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.true)
      (oldKeyReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) := by
  let next := oldKeyReturnRun n Bool.false rest s
  have safe := oldKeyReturn_safe n Bool.false rest s (regularDerivativeBounds Bool.true)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (oldKeyReturn_observed n pos rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldKey_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (regularDerivativeBounds Bool.true) oldKeyProgram (uniformGradState RegularUniform.seed.val) t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord)) := by
  let modelRest := (valueRest rest)
  obtain ⟨grad,head,words,frame⟩ := oldRegular_gradients Bool.true modelRest RegularUniform.seed
  have input (i : Nat) : (grad.mem "input0" i).read .bf16=value16 qUniform := by
    rw [frame "input0" (by decide) i]
    exact (uniform_score_inputs RegularUniform.seed.val).query i
  obtain ⟨dot,tail,_,slots⟩ := oldKeyKeyGradDot_execution Bool.false modelRest grad (regularDerivativeBounds Bool.true)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cell (g : Fin 2) :
      (dot.mem "vbmm_3" (g.val*16384)).read .bf16=value16 (if g.val=0 then FP.cast .bf16 .ieeeValue RegularUniform.keyDotWord else zero16) := by
    have n : g.val<32 := by have hg:=g.isLt; omega
    have read (q : Fin 128) :
        (grad.mem "vmul_1" (g.val*16384+q.val*128)).read .bf16=value16 (if g.val=0 then RegularUniform.keyColumn q else zero16) := by
      simpa only [Fin.val_zero,Nat.add_zero] using
        (words g q (0 : Fin 128)).trans (congrArg value16 (RegularGradient.old_key_cell g q))
    have word := oldKeyKeyGradDot_selected_word modelRest grad g input read
    have w := (slots g.val n (0,0,PUnit.unit)).trans word
    simpa only [dotOffset,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using read_cell (d:=.bf16) w
  obtain ⟨total, hTrace, summed⟩ :=
    runHeads 262144 (by decide) (Nat.le_refl _) rest dot (cell 0) (cell 1)
  obtain ⟨out, finalTrace, outWord⟩ :=
    runOutput 262144 (by decide) (Nat.le_refl _) modelRest total summed
  refine ⟨out, ?_, outWord⟩
  simpa only [oldKeyProgram,oldRegularGradientPrefix,oldRegularBackwardPrefix,oldRegularPublishedPrefix,
    oldRegularProbabilityPrefix,oldRegularCausalScorePrefix,oldKeySumHeads,oldKeyReturn,List.append_assoc] using
    head.concat (tail.concat (hTrace.concat finalTrace))

#axiomsClean oldKeyKeyGradDot_selected_word
#axiomsClean oldKeySumHeads_selected
#axiomsClean oldKeySumHeads_arithmetic
#axiomsClean oldKey_execution
end
end VeriTile.Triton.FP.BaddbmmMask
