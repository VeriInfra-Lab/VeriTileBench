import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryDerivative
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryQueryGradDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryReturnMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dq.Proofs.FP.NewMlaQueryQueryGradScaleMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyMapWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

theorem newMlaQueryQueryGradDot_row (k : Fin 128) :
    newMlaQueryQueryGradDotAddrA 0 5 k.val = 5*128+k.val := by
  have hk := k.isLt
  unfold newMlaQueryQueryGradDotAddrA
  omega

theorem newMlaQueryQueryGradDot_word (rest : Algebra Carrier) (s : State Carrier)
    (keys : ∀ i, (s.mem "input1" i).read .bf16=value16 kUniform)
    (grad : ∀ j : Fin 128, (s.mem "candidate_vto_copy_3" (5*128+j.val)).read .bf16 =
      value16 ((fun _=>zero16) j)) :
    newMlaQueryQueryGradDotMatrix Bool.true rest s 0 (5,0,PUnit.unit) =
      Cell.mk .bf16 (value16 (zero16)) := by
  let a := newMlaQueryQueryGradDotInputA s 0
  let b := newMlaQueryQueryGradDotInputB s 0
  have left (j : Fin 128) : a (5,j,PUnit.unit)=value16 ((fun _=>zero16) j) := by
    change (s.mem "candidate_vto_copy_3" (newMlaQueryQueryGradDotAddrA 0 5 j.val)).read .bf16=_
    rw [newMlaQueryQueryGradDot_row]
    exact grad j
  have value := ordered_words rest a b (5 : Fin 128) (0 : Fin 192)
    (fun _=>zero16) (fun _=>kUniform) left (fun _=>keys _)
  have dot : wordDot 128 (fun _=>zero16) (fun _=>kUniform)=zero32 := by decide +kernel
  have w := value.trans (congrArg value32 dot)
  change Cell.mk .bf16 ((profile Bool.true rest).cast none .fp32 .bf16
    (oracle rest 128 128 192 a b (5,0,PUnit.unit)))=_
  change oracle rest 128 128 192 a b (5,0,PUnit.unit)=value32 (zero32) at w
  rw [w]
  have narrow : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
  exact congrArg (fun x=>Cell.mk .bf16 (value16 x)) narrow

attribute [local irreducible] profile newMlaQueryQueryGradScaleRun in
theorem newMlaQuery_scale_observed (n : Nat) (within : 960<n) (rest : Algebra Carrier) (s : State Carrier)
    (zero : (s.mem "candidate_vbmm_2" 960).read .bf16=value16 zero16) :
    (newMlaQueryQueryGradScaleRun n Bool.true rest s).val.mem "candidate_vmul" 960 =
      Cell.mk .bf16 (value16 zero16) := by
  have cell := newMlaQueryQueryGradScale_cell n Bool.true rest s ⟨960,within⟩
  have address : 960 / 24576 % 8 * 24576 + 960 / 192 % 128 * 192 + 960 % 192 = 960 := by decide +kernel
  simp only [Fin.val_mk,address,zero] at cell
  have zero_mul : FP.mul .ieeeValue zero16 (FP.cast .bf16 .ieeeValue (scaleWord Bool.true))=zero16 := by decide +kernel
  exact cell.trans (congrArg (Cell.mk .bf16) ((exact_keyScale rest zero16).trans (congrArg value16 zero_mul)))

attribute [local irreducible] profile newMlaQueryReturnRun in
theorem newMlaQueryReturn_observed (n : Nat) (within : 960<n) (rest : Algebra Carrier) (s : State Carrier) :
    (newMlaQueryReturnRun n Bool.true rest s).val.mem "out" 960 =
      Cell.mk .bf16 ((s.mem "candidate_vmul" 960).read .bf16) := by
  have cell := newMlaQueryReturn_cell n Bool.true rest s ⟨960,within⟩
  have address : 960 / 98304 % 2 * 98304 + 960 / 24576 % 4 * 24576 +
      960 / 192 % 128 * 192 + 960 % 192 = 960 := by decide +kernel
  simpa only [Fin.val_mk,address] using cell

attribute [local irreducible] ComputeKernel.surfaceBody profile

attribute [local irreducible] newMlaQueryReturnRun in
private theorem runOutput (n : Nat) (inside : 960 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vmul" 960).read .bf16 = value16 (zero16)) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaQueryReturnWidth n).surfaceBody s t ∧
      t.mem "out" 960 = Cell.mk .bf16 (value16 (zero16)) := by
  let next := newMlaQueryReturnRun n Bool.true rest s
  have safe := newMlaQueryReturn_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property,safe⟩,
    (newMlaQueryReturn_observed n inside rest s).trans (congrArg (Cell.mk .bf16) word)⟩

attribute [local irreducible] newMlaQueryQueryGradScaleRun in
private theorem runScale (n : Nat) (inside : 960 < n) (fit : n ≤ 196608)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "candidate_vbmm_2" 960).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.true rest) keyBounds (newMlaQueryQueryGradScaleWidth n).surfaceBody s t ∧
      (t.mem "candidate_vmul" 960).read .bf16 = value16 zero16 := by
  let next := newMlaQueryQueryGradScaleRun n Bool.true rest s
  have safe := newMlaQueryQueryGradScale_safe n Bool.true rest s keyBounds
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property,safe⟩,
    read_cell (d := .bf16) (newMlaQuery_scale_observed n inside rest s word)⟩

theorem newMlaQuery_execution (rest : Algebra Carrier) :
    ∃ t, Trace (profile Bool.true rest) keyBounds newMlaQueryProgram queryWitnessState t ∧
      t.mem "out" 960=Cell.mk .bf16 (value16 (zero16)) := by
  obtain ⟨prepared,pTrace,pWords,frame⟩ :=
    newMlaQuery_gradients rest queryWitnessState query_witness_inputs query_witness_grad
  have keys (i : Nat) : (prepared.mem "input1" i).read .bf16=value16 kUniform := by
    rw [frame i]
    exact query_witness_inputs.key i
  obtain ⟨dot,dTrace,_,dWords⟩ := newMlaQueryQueryGradDot_execution Bool.true rest prepared keyBounds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have slot := (dWords 0 (by decide) (5,0,PUnit.unit)).trans
    (newMlaQueryQueryGradDot_word rest prepared keys pWords)
  have word : (dot.mem "candidate_vbmm_2" 960).read .bf16=value16 (zero16) := by
    have atWord : TiledDot.offset [128,192] 0 (5,0,PUnit.unit)=960 := by decide +kernel
    rw [atWord] at slot
    exact read_cell (d:=.bf16) slot
  obtain ⟨scale, scaleTrace, scaleWord⟩ := runScale 196608 (by decide) (Nat.le_refl _) rest dot word
  obtain ⟨out, outTrace, outWord⟩ := runOutput 196608 (by decide) (Nat.le_refl _) rest scale scaleWord
  refine ⟨out, ?_, outWord⟩
  simpa only [newMlaQueryProgram,newMlaQueryGradientPrefix,newMlaKeyProbabilityPrefix,
    newMlaForwardCausalScorePrefix,newMlaQueryReturn,newMlaQueryQueryGradScale,List.append_assoc] using
    pTrace.concat (dTrace.concat (scaleTrace.concat outTrace))

#axiomsClean runScale
#axiomsClean runOutput
#axiomsClean newMlaQueryQueryGradDot_word
#axiomsClean newMlaQuery_execution
end
end VeriTile.Triton.FP.BaddbmmMask
