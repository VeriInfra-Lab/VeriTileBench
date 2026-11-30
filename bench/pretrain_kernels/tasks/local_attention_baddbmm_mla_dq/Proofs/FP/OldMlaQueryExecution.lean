import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryDerivative
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryQueryGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.OldMlaQueryReturnMap


namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

theorem oldMlaQueryQueryGradDot_row (k : Fin 128) :
    oldMlaQueryQueryGradDotAddrA 0 5 k.val = 5*128+k.val := by
  have hk := k.isLt
  unfold oldMlaQueryQueryGradDotAddrA
  omega

theorem oldMlaQueryQueryGradDot_word (rest : Algebra Carrier) (s : State Carrier)
    (keys : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform)
    (grad : ∀ j : Fin 128, (s.mem "vmul_1" (5*128+j.val)).read .bf16 =
      value16 (QueryGradient.oldScaledRow j)) :
    oldMlaQueryQueryGradDotMatrix Bool.true rest s 0 (5,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) := by
  let a := oldMlaQueryQueryGradDotInputA s 0
  let b := oldMlaQueryQueryGradDotInputB s 0
  have left (j : Fin 128) : a (5,j,PUnit.unit)=value16 (QueryGradient.oldScaledRow j) := by
    change (s.mem "vmul_1" (oldMlaQueryQueryGradDotAddrA 0 5 j.val)).read .bf16=_
    rw [oldMlaQueryQueryGradDot_row]
    exact grad j
  have value := ordered_words rest a b (5 : Fin 128) (0 : Fin 192)
    QueryGradient.oldScaledRow (fun _=>kUniform) left (fun _=>keys _)
  have w := value.trans (congrArg value32 QueryGradient.old_dot)
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 128 128 192 a b (5,0,PUnit.unit)))=_
  change oracle rest 128 128 192 a b (5,0,PUnit.unit)=value32 (QueryGradient.oldDotWord) at w
  rw [w]
  rfl

attribute [local irreducible] profile oldMlaQueryReturnRun in
theorem oldMlaQueryReturn_observed (n : Nat) (within : 960<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldMlaQueryReturnRun n Bool.true rest s).val.mem "out" 960 =
      Cell.mk .bf16 ((s.mem "vbmm_3" 960).read .bf16) := by
  have cell := oldMlaQueryReturn_cell n Bool.true rest s ⟨960,within⟩
  have address : 960 / 98304 % 2 * 98304 + 960 / 24576 % 4 * 24576 +
      960 / 192 % 128 * 192 + 960 % 192 = 960 := by decide +kernel
  simpa only [Fin.val_mk,address] using cell

attribute [local irreducible] ComputeKernel.surfaceBody profile

attribute [local irreducible] oldMlaQueryReturnRun in
private theorem runOutput (n : Nat) (inside : 960 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "vbmm_3" 960).read .bf16 = value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (oldMlaQueryReturnWidth n).surfaceBody s t ∧
      t.mem "out" 960 = Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) := by
  let next := oldMlaQueryReturnRun n Bool.true rest s
  have safe := oldMlaQueryReturn_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property,safe⟩,
    (oldMlaQueryReturn_observed n inside rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldMlaQuery_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.true rest) keyBounds oldMlaQueryProgram queryWitnessState t ∧
      t.mem "out" 960=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord)) := by
  obtain ⟨prepared,pTrace,pWords,frame⟩ :=
    oldMlaQuery_gradients rest queryWitnessState query_witness_inputs query_witness_grad
  have keys (i : Nat) : (prepared.mem "input1" i).read .bf16=value16 kUniform := by
    rw [frame i]
    exact query_witness_inputs.key i
  obtain ⟨dot,dTrace,_,dWords⟩ := oldMlaQueryQueryGradDot_execution Bool.true rest prepared keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slot := (dWords 0 (by decide) (5,0,PUnit.unit)).trans
    (oldMlaQueryQueryGradDot_word rest prepared keys pWords)
  have word : (dot.mem "vbmm_3" 960).read .bf16=value16 (FP.cast .bf16 .ieeeValue QueryGradient.oldDotWord) := by
    have atWord : TiledDot.offset [128,192] 0 (5,0,PUnit.unit)=960 := by decide +kernel
    rw [atWord] at slot
    exact read_cell (d:=.bf16) slot
  obtain ⟨out, outTrace, outWord⟩ := runOutput 196608 (by decide) (Nat.le_refl _) rest dot word
  refine ⟨out, ?_, outWord⟩
  simpa only [oldMlaQueryProgram,oldMlaQueryGradientPrefix,oldMlaKeyProbabilityPrefix,
    oldMlaForwardCausalScorePrefix,oldMlaQueryReturn,List.append_assoc] using pTrace.concat (dTrace.concat outTrace)

#axiomsClean runOutput
#axiomsClean oldMlaQueryQueryGradDot_word
#axiomsClean oldMlaQuery_execution
end
end VeriTile.Triton.FP.BaddbmmMask
