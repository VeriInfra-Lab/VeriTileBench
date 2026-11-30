import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularConvertedGradient
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewKeyKeyGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewKeyReturnMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.KeySumHeads
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewKeyKeyGradScaleWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem newKeyKeyGradDot_selected_index (g : Fin 2) (q : Fin 128) :
    newKeyKeyGradDotAddrB g.val q.val 0=g.val*16384+q.val*128 := by
  have hg:=g.isLt
  have hq:=q.isLt
  unfold newKeyKeyGradDotAddrB
  omega

theorem newKeyKeyGradDot_selected_word (rest : Algebra Carrier) (s : State Carrier) (g : Fin 2)
    (original : ∀ i, (s.mem "input0" i).read .bf16=value16 qUniform)
    (grad : ∀ q : Fin 128, (s.mem "candidate_vto_copy_3" (g.val*16384+q.val*128)).read .bf16 =
       value16 (zero16)) :
    newKeyKeyGradDotMatrix Bool.false rest s g.val (0,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (zero16)) := by
  let a := newKeyKeyGradDotInputA s g.val
  let b := newKeyKeyGradDotInputB s g.val
  have right (q : Fin 128) : b (q,0,PUnit.unit)=
      value16 (zero16) := by
    change (s.mem "candidate_vto_copy_3" (newKeyKeyGradDotAddrB g.val q.val 0)).read .bf16=_
    rw [newKeyKeyGradDot_selected_index]
    exact grad q
  have ordered := ordered_words rest a b (0 : Fin 128) (0 : Fin 128) (fun _=>qUniform)
    (fun _=>zero16)
    (fun _=>original _) right
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16 (oracle rest 128 128 128 a b (0,0,PUnit.unit)))=_
  have dot : wordDot 128 (fun _=>qUniform) (fun _=>zero16)=zero32 := by decide +kernel
  have w := ordered.trans (congrArg value32 dot)
  change oracle rest 128 128 128 a b (0,0,PUnit.unit)=value32 zero32 at w
  rw [w]
  have round : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
  exact congrArg (fun x=>Cell.mk .bf16 (value16 x)) round

attribute [local irreducible] newKeySumHeadsRun in
theorem newKeySumHeads_selected (n : Nat) (positive : 0<n) (rest : Algebra Carrier) (s : State Carrier)
    (a b w : FP.Value .bf16)
    (first : (s.mem "candidate_vmul" 0).read .bf16=value16 a)
    (second : (s.mem "candidate_vmul" 16384).read .bf16=value16 b)
    (result : FP.add .ieeeValue (FP.add .ieeeValue zero16 a) b=w) :
    ((newKeySumHeadsRun n rest s).val.mem "candidate_vsum_1" 0).read .bf16=value16 w := by
  have cell : (newKeySumHeadsRun n rest s).val.mem "candidate_vsum_1" 0 =
      Cell.mk .bf16 (keyHeadsResult "candidate_vmul" n s ⟨0,positive⟩) :=
    newKeySumHeads_cell n rest s ⟨0,positive⟩
  rw [cell,keyHeadsOrigin "candidate_vmul" n positive s a b first second,result]
  rfl

theorem newKeySumHeads_arithmetic :
    FP.add .ieeeValue (FP.add .ieeeValue zero16 zero16) zero16=zero16 := by decide +kernel

attribute [local irreducible] profile newKeyReturnRun in
theorem newKeyReturn_observed (n : Nat) (within : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (newKeyReturnRun n Bool.false rest s).val.mem "out" 0 =
      Cell.mk .bf16 ((s.mem "candidate_vsum_1" 0).read .bf16) := by
  simpa using newKeyReturn_cell n Bool.false rest s ⟨0,within⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile newKeyReturnRun newKeySumHeadsRun

private theorem runHeads (n : Nat) (pos : 0 < n) (fit : n ≤ 262144) (rest : Algebra Carrier)
    (s : State Carrier)
    (first : (s.mem "candidate_vmul" 0).read .bf16 = value16 (zero16))
    (second : (s.mem "candidate_vmul" 16384).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (regularDerivativeBounds Bool.true)
      (newKeySumHeadsWidth n).surfaceBody s t ∧
      (t.mem "candidate_vsum_1" 0).read .bf16 = value16 (zero16) := by
  let next := newKeySumHeadsRun n rest s
  have safe := newKeySumHeads_safe n rest s (regularDerivativeBounds Bool.true)
    (by decide +kernel) (fit.trans (by decide +kernel))
  exact ⟨next.val, ⟨next.property, safe⟩,
    newKeySumHeads_selected n pos rest s (zero16) zero16 (zero16)
      first second newKeySumHeads_arithmetic⟩

private theorem runOutput (n : Nat) (pos : 0 < n) (fit : n ≤ 262144)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vsum_1" 0).read .bf16 = value16 (zero16)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.true)
      (newKeyReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (zero16)) := by
  let next := newKeyReturnRun n Bool.false rest s
  have safe := newKeyReturn_safe n Bool.false rest s (regularDerivativeBounds Bool.true)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (newKeyReturn_observed n pos rest s).trans (congrArg (Cell.mk .bf16) word)⟩

attribute [local irreducible] newKeyKeyGradScaleRun in
private theorem runScale (n : Nat) (inside : 16384 < n) (fit : n ≤ 524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (cells : ∀ g : Fin 2, (s.mem "candidate_vbmm_2" (g.val*16384)).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.true)
      (newKeyKeyGradScaleWidth n).surfaceBody s t ∧
      (∀ g : Fin 2, (t.mem "candidate_vmul" (g.val*16384)).read .bf16 = value16 zero16) := by
  let next := newKeyKeyGradScaleRun n Bool.false rest s
  have safe := newKeyKeyGradScale_safe n Bool.false rest s (regularDerivativeBounds Bool.true)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  refine ⟨next.val, ⟨next.property, safe⟩, ?_⟩
  intro g
  let offset := g.val * 16384
  have gWithin := g.isLt
  have ltWidth : offset < n := by unfold offset; omega
  have ltBounds : offset < 524288 := ltWidth.trans_le fit
  have result := read_cell (d := .bf16)
    (newKeyKeyGradScale_word n offset ltWidth ltBounds rest s zero16 (cells g))
  have zero : FP.mul .ieeeValue zero16 (FP.cast .bf16 .ieeeValue (scaleWord Bool.false)) = zero16 := by
    decide +kernel
  exact result.trans (congrArg value16 zero)

theorem newKey_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (regularDerivativeBounds Bool.true) newKeyProgram (uniformGradState RegularUniform.seed.val) t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (zero16)) := by
  let modelRest := (valueRest rest)
  have zeroes : ∀ g q k, (fun _ _ k=>k=(0 : Fin 128)) g q k → RegularGradient.raw Bool.true RegularUniform.seed g q k=zero32 := by
    intro g q k h
    change k=(0 : Fin 128) at h
    subst k
    exact RegularGradient.new_key_cell g q
  obtain ⟨grad,head,words,frame⟩ := newRegular_gradients Bool.true modelRest RegularUniform.seed (fun _ _ k=>k=(0 : Fin 128)) zeroes
  have input (i : Nat) : (grad.mem "input0" i).read .bf16=value16 qUniform := by
    rw [frame "input0" (by decide) i]
    exact (uniform_score_inputs RegularUniform.seed.val).query i
  obtain ⟨dot,tail,_,slots⟩ := newKeyKeyGradDot_execution Bool.false modelRest grad (regularDerivativeBounds Bool.true)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cell (g : Fin 2) :
      (dot.mem "candidate_vbmm_2" (g.val*16384)).read .bf16=value16 (zero16) := by
    have n : g.val<32 := by have hg:=g.isLt; omega
    have read (q : Fin 128) :
        (grad.mem "candidate_vto_copy_3" (g.val*16384+q.val*128)).read .bf16=value16 zero16 := by
      simpa only [Fin.val_zero,Nat.add_zero] using words g q (0 : Fin 128) (show (0 : Fin 128)=0 from rfl)
    have word := newKeyKeyGradDot_selected_word modelRest grad g input read
    have w := (slots g.val n (0,0,PUnit.unit)).trans word
    simpa only [dotOffset,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using read_cell (d:=.bf16) w
  obtain ⟨scaled, sTrace, scaledWord⟩ := runScale 524288 (by decide) (Nat.le_refl _) modelRest dot cell
  obtain ⟨total, hTrace, summed⟩ :=
    runHeads 262144 (by decide) (Nat.le_refl _) rest scaled (scaledWord 0) (scaledWord 1)
  obtain ⟨out, finalTrace, outWord⟩ :=
    runOutput 262144 (by decide) (Nat.le_refl _) modelRest total summed
  refine ⟨out, ?_, outWord⟩
  simpa only [newKeyProgram,newRegularGradientPrefix,newRegularBackwardPrefix,newRegularPublishedPrefix,
    newRegularProbabilityPrefix,newRegularCausalScorePrefix,newKeyKeyGradScale,newKeySumHeads,newKeyReturn,
    List.append_assoc] using head.concat (tail.concat (sTrace.concat (hTrace.concat finalTrace)))

#axiomsClean newKeyKeyGradDot_selected_word
#axiomsClean newKeySumHeads_selected
#axiomsClean newKeySumHeads_arithmetic
#axiomsClean newKey_execution
end
end VeriTile.Triton.FP.BaddbmmMask
