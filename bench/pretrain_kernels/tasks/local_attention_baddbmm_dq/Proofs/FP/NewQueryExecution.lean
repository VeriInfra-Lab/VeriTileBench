import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularConvertedGradient
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.NewQueryQueryGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.NewQueryReturnMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.NewQueryQueryGradScaleWord

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem newQueryQueryGradDot_selected_index (k : Fin 128) :
    newQueryQueryGradDotAddrA 0 RegularUniform.seed.val k.val = 22*128+k.val := by
  have hk:=k.isLt
  change newQueryQueryGradDotAddrA 0 22 k.val = 2816 + k.val
  have h0 : (2816 + k.val) / 262144 = 0 := by omega
  have h1 : (2816 + k.val) / 16384 = 0 := by omega
  have h2 : (2816 + k.val) / 128 = 22 := by omega
  have h3 : (2816 + k.val) % 128 = k.val := by omega
  simp [newQueryQueryGradDotAddrA, h0, h1, h2, h3]

theorem newQueryQueryGradDot_selected_word (rest : Algebra Carrier) (s : State Carrier)
    (original : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform)
    (grad : ∀ k : Fin 128, (s.mem "candidate_vto_copy_3" (22*128+k.val)).read .bf16 =
       value16 (zero16)) :
    newQueryQueryGradDotMatrix Bool.false rest s 0 (RegularUniform.seed,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (zero16)) := by
  let a := newQueryQueryGradDotInputA s 0
  let b := newQueryQueryGradDotInputB s 0
  have left (k : Fin 128) : a (RegularUniform.seed,k,PUnit.unit)=value16 (zero16) := by
    change (s.mem "candidate_vto_copy_3" (newQueryQueryGradDotAddrA 0 RegularUniform.seed.val k.val)).read .bf16=_
    rw [newQueryQueryGradDot_selected_index]
    exact grad k
  have ordered := ordered_words rest a b RegularUniform.seed (0 : Fin 128)
    (fun _=>zero16) (fun _=>kUniform) left (fun _=>original _)
  have dot : wordDot 128 (fun _=>zero16) (fun _=>kUniform)=zero32 := by decide +kernel
  have w := ordered.trans (congrArg value32 dot)
  change oracle rest 128 128 128 a b (RegularUniform.seed,0,PUnit.unit)=value32 (zero32) at w
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16 (oracle rest 128 128 128 a b (RegularUniform.seed,0,PUnit.unit)))=_
  rw [w]
  have round : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
  exact congrArg (fun x=>Cell.mk .bf16 (value16 x)) round

attribute [local irreducible] profile newQueryReturnRun in
theorem newQueryReturn_observed (n : Nat) (within : 2816<n) (rest : Algebra Carrier) (s : State Carrier) :
    (newQueryReturnRun n Bool.false rest s).val.mem "out" 2816 =
      Cell.mk .bf16 ((s.mem "candidate_vmul" 2816).read .bf16) := by
  simpa using newQueryReturn_cell n Bool.false rest s ⟨2816,within⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile newQueryReturnRun

private theorem runOutput (n : Nat) (inside : 2816 < n) (widthFit : n ≤ 524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vmul" 2816).read .bf16 = value16 (zero16)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.false)
      (newQueryReturnWidth n).surfaceBody s t ∧ t.mem "out" 2816 = Cell.mk .bf16 (value16 (zero16)) := by
  let next := newQueryReturnRun n Bool.false rest s
  have safe := newQueryReturn_safe n Bool.false rest s (regularDerivativeBounds Bool.false)
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (newQueryReturn_observed n inside rest s).trans (congrArg (Cell.mk .bf16) word)⟩

attribute [local irreducible] newQueryQueryGradScaleRun in
private theorem runScale (n : Nat) (inside : 2816 < n) (widthFit : n ≤ 524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vbmm_2" 2816).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.false)
      (newQueryQueryGradScaleWidth n).surfaceBody s t ∧
      (t.mem "candidate_vmul" 2816).read .bf16 = value16 zero16 := by
  let next := newQueryQueryGradScaleRun n Bool.false rest s
  have safe := newQueryQueryGradScale_safe n Bool.false rest s (regularDerivativeBounds Bool.false)
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  have rounded := read_cell (d := .bf16)
    (newQueryQueryGradScale_word n 2816 inside (by decide) rest s zero16 word)
  have zero : FP.mul .ieeeValue zero16 (FP.cast .bf16 .ieeeValue (scaleWord Bool.false)) = zero16 := by
    decide +kernel
  exact ⟨next.val, ⟨next.property, safe⟩, rounded.trans (congrArg value16 zero)⟩

theorem newQuery_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.false) newQueryProgram (uniformGradState RegularUniform.seed.val) t ∧
      t.mem "out" 2816=Cell.mk .bf16 (value16 (zero16)) := by
  let modelRest := rest
  have zeroes : ∀ g q k, (fun g q _=>g=(0 : Fin 2) ∧ q=RegularUniform.seed) g q k → RegularGradient.raw Bool.true RegularUniform.seed g q k=zero32 := by
    intro g q k h
    change g=(0 : Fin 2) ∧ q=RegularUniform.seed at h
    obtain ⟨h0,h5⟩ := h
    subst g
    subst q
    exact RegularGradient.new_query_cell k
  obtain ⟨grad,head,words,frame⟩ := newRegular_gradients Bool.false modelRest RegularUniform.seed (fun g q _=>g=(0 : Fin 2) ∧ q=RegularUniform.seed) zeroes
  have input (i : Nat) : (grad.mem "input1" i).read .bf16=value16 kUniform := by
    rw [frame "input1" (by decide) i]
    exact (uniform_score_inputs RegularUniform.seed.val).key i
  obtain ⟨dot,tail,_,slots⟩ := newQueryQueryGradDot_execution Bool.false modelRest grad (regularDerivativeBounds Bool.false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cell : (dot.mem "candidate_vbmm_2" 2816).read .bf16=value16 (zero16) := by
    have read (k : Fin 128) :
        (grad.mem "candidate_vto_copy_3" (22*128+k.val)).read .bf16=value16 zero16 := by
      exact words (0 : Fin 2) RegularUniform.seed k (show (0 : Fin 2)=0 ∧ RegularUniform.seed=RegularUniform.seed from ⟨rfl,rfl⟩)
    have word := newQueryQueryGradDot_selected_word modelRest grad input read
    have w := (slots 0 (by decide) (RegularUniform.seed,0,PUnit.unit)).trans word
    exact read_cell (d:=.bf16) w
  obtain ⟨scaled, sTrace, scaledWord⟩ := runScale 524288 (by decide) (Nat.le_refl _) modelRest dot cell
  obtain ⟨out, finalTrace, outWord⟩ := runOutput 524288 (by decide) (Nat.le_refl _) modelRest scaled scaledWord
  refine ⟨out, ?_, outWord⟩
  simpa only [newQueryProgram,newRegularGradientPrefix,newRegularBackwardPrefix,newRegularPublishedPrefix,
    newRegularProbabilityPrefix,newRegularCausalScorePrefix,newQueryReturn,
    newQueryQueryGradScale,List.append_assoc] using
    head.concat (tail.concat (sTrace.concat finalTrace))

#axiomsClean newQueryQueryGradDot_selected_word
#axiomsClean newQuery_execution
end
end VeriTile.Triton.FP.BaddbmmMask
