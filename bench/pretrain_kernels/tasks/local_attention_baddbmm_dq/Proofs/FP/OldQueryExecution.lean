import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldRegularConvertedGradient
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.OldQueryQueryGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.OldQueryReturnMap

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem oldQueryQueryGradDot_selected_index (k : Fin 128) :
    oldQueryQueryGradDotAddrA 0 RegularUniform.seed.val k.val = 22*128+k.val := by
  have hk:=k.isLt
  change oldQueryQueryGradDotAddrA 0 22 k.val = 2816 + k.val
  have h0 : (2816 + k.val) / 262144 = 0 := by omega
  have h1 : (2816 + k.val) / 16384 = 0 := by omega
  have h2 : (2816 + k.val) / 128 = 22 := by omega
  have h3 : (2816 + k.val) % 128 = k.val := by omega
  simp [oldQueryQueryGradDotAddrA, h0, h1, h2, h3]

theorem oldQueryQueryGradDot_selected_word (rest : Algebra Carrier) (s : State Carrier)
    (original : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform)
    (grad : ∀ k : Fin 128, (s.mem "vmul_1" (22*128+k.val)).read .bf16 =
       value16 (RegularUniform.queryRow k)) :
    oldQueryQueryGradDotMatrix Bool.false rest s 0 (RegularUniform.seed,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) := by
  let a := oldQueryQueryGradDotInputA s 0
  let b := oldQueryQueryGradDotInputB s 0
  have left (k : Fin 128) : a (RegularUniform.seed,k,PUnit.unit)=value16 (RegularUniform.queryRow k) := by
    change (s.mem "vmul_1" (oldQueryQueryGradDotAddrA 0 RegularUniform.seed.val k.val)).read .bf16=_
    rw [oldQueryQueryGradDot_selected_index]
    exact grad k
  have ordered := ordered_words rest a b RegularUniform.seed (0 : Fin 128)
    (RegularUniform.queryRow) (fun _=>kUniform) left (fun _=>original _)
  have dot := RegularUniform.query_dot
  have w := ordered.trans (congrArg value32 dot)
  change oracle rest 128 128 128 a b (RegularUniform.seed,0,PUnit.unit)=value32 (RegularUniform.queryDotWord) at w
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16 (oracle rest 128 128 128 a b (RegularUniform.seed,0,PUnit.unit)))=_
  rw [w]
  rfl

attribute [local irreducible] profile oldQueryReturnRun in
theorem oldQueryReturn_observed (n : Nat) (within : 2816<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldQueryReturnRun n Bool.false rest s).val.mem "out" 2816 =
      Cell.mk .bf16 ((s.mem "vbmm_3" 2816).read .bf16) := by
  simpa using oldQueryReturn_cell n Bool.false rest s ⟨2816,within⟩

attribute [local irreducible] ComputeKernel.surfaceBody profile oldQueryReturnRun

private theorem runOutput (n : Nat) (inside : 2816 < n) (widthFit : n ≤ 524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "vbmm_3" 2816).read .bf16 = value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.false)
      (oldQueryReturnWidth n).surfaceBody s t ∧ t.mem "out" 2816 = Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) := by
  let next := oldQueryReturnRun n Bool.false rest s
  have safe := oldQueryReturn_safe n Bool.false rest s (regularDerivativeBounds Bool.false)
    (widthFit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (oldQueryReturn_observed n inside rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldQuery_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds Bool.false) oldQueryProgram (uniformGradState RegularUniform.seed.val) t ∧
      t.mem "out" 2816=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord)) := by
  let modelRest := rest
  obtain ⟨grad,head,words,frame⟩ := oldRegular_gradients Bool.false modelRest RegularUniform.seed
  have input (i : Nat) : (grad.mem "input1" i).read .bf16=value16 kUniform := by
    rw [frame "input1" (by decide) i]
    exact (uniform_score_inputs RegularUniform.seed.val).key i
  obtain ⟨dot,tail,_,slots⟩ := oldQueryQueryGradDot_execution Bool.false modelRest grad (regularDerivativeBounds Bool.false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cell : (dot.mem "vbmm_3" 2816).read .bf16=value16 (FP.cast .bf16 .ieeeValue RegularUniform.queryDotWord) := by
    have read (k : Fin 128) :
        (grad.mem "vmul_1" (22*128+k.val)).read .bf16=value16 (RegularUniform.queryRow k) := by
      exact (words (0 : Fin 2) RegularUniform.seed k).trans (congrArg value16 (RegularGradient.old_query_cell k))
    have word := oldQueryQueryGradDot_selected_word modelRest grad input read
    have w := (slots 0 (by decide) (RegularUniform.seed,0,PUnit.unit)).trans word
    exact read_cell (d:=.bf16) w
  obtain ⟨out, finalTrace, outWord⟩ := runOutput 524288 (by decide) (Nat.le_refl _) modelRest dot cell
  refine ⟨out, ?_, outWord⟩
  simpa only [oldQueryProgram,oldRegularGradientPrefix,oldRegularBackwardPrefix,oldRegularPublishedPrefix,
    oldRegularProbabilityPrefix,oldRegularCausalScorePrefix,oldQueryReturn,List.append_assoc] using
    head.concat (tail.concat finalTrace)

#axiomsClean oldQueryQueryGradDot_selected_word
#axiomsClean oldQuery_execution
end
end VeriTile.Triton.FP.BaddbmmMask
