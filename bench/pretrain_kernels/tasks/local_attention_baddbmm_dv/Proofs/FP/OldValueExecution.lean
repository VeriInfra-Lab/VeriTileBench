import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldForwardCausalProbabilitiesSplit
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.OldValueEndDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapReturn
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.ValueSumHeads

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldValueReturn_origin (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldValueReturnRun n Bool.false rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "vsum_1" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    oldValueReturn_cell n Bool.false rest s ⟨0,pos⟩

attribute [local irreducible] oldValueReturnRun

theorem oldValueSumHeads_origin (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier)
    (first : (s.mem "vbmm_2" 0).read .bf16=value16 (resultWord Bool.false))
    (second : (s.mem "vbmm_2" 16384).read .bf16=value16 zero16) :
    (oldValueSumHeadsRun n rest s).val.mem "vsum_1" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  have c := oldValueSumHeads_cell n rest s ⟨0,pos⟩
  rw [sumHeadsOrigin "vbmm_2" n pos s _ _ first second] at c
  have word : FP.add .ieeeValue (FP.add .ieeeValue zero16 (resultWord Bool.false)) zero16 =
      resultWord Bool.false := by decide +kernel
  rw [word] at c
  exact c

attribute [local irreducible] oldValueSumHeadsRun valueRest

private theorem runHeads (n : Nat) (pos : 0 < n) (rest : Algebra Carrier) (s : State Carrier)
    (b : RegionName → Nat) (inputFit : 524288 ≤ b "vbmm_2")
    (outputFit : n ≤ b "vsum_1")
    (first : (s.mem "vbmm_2" 0).read .bf16 = value16 (resultWord Bool.false))
    (second : (s.mem "vbmm_2" 16384).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) b (oldValueSumHeadsWidth n).surfaceBody s t ∧
      (t.mem "vsum_1" 0).read .bf16 = value16 (resultWord Bool.false) := by
  let next := oldValueSumHeadsRun n rest s
  exact ⟨next.val, ⟨next.property, oldValueSumHeads_safe n rest s b inputFit outputFit⟩,
    read_cell (oldValueSumHeads_origin n pos rest s first second)⟩

private theorem runOutput (n : Nat) (pos : 0 < n) (rest : Algebra Carrier) (s : State Carrier)
    (b : RegionName → Nat) (inputFit : 262144 ≤ b "vsum_1") (outputFit : n ≤ b "out")
    (word : (s.mem "vsum_1" 0).read .bf16 = value16 (resultWord Bool.false)) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) b (oldValueReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let next := oldValueReturnRun n Bool.false (valueRest rest) s
  exact ⟨next.val, ⟨next.property, oldValueReturn_safe n Bool.false (valueRest rest) s b outputFit inputFit⟩,
    (oldValueReturn_origin n pos (valueRest rest) s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldValue_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (valueBounds Bool.false) oldValueProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let M := profile Bool.false (valueRest rest)
  let b := valueBounds Bool.false
  obtain ⟨p,pTrace,pWords,vWord⟩ := oldForward_causal_probabilities (valueRest rest) s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := oldValueEndDot_execution Bool.false (valueRest rest) p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have selected (g : Fin 2) :
      dot.mem "vbmm_2" (g.val*16384)=
        Cell.mk .bf16 (value16 (if g.val=0 then resultWord Bool.false else zero16)) := by
    have below : g.val<32 := g.isLt.trans_le (by decide)
    let G : Fin 32 := ⟨g.val,below⟩
    have p0 (q : Fin 128) : (p.mem "vto_copy_1" (g.val*16384+q.val*128)).read .bf16 =
        value16 (Causal.prob Bool.false q 0) := by
      simpa only [G,Fin.val_zero,Nat.add_zero] using pWords G q 0
    have h := (dotCell g.val below (0,0,PUnit.unit)).trans
      (oldValueEndDot_output (valueRest rest) p g p0 vWord)
    simpa only [dotOffset,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using h
  have first : (dot.mem "vbmm_2" 0).read .bf16=value16 (resultWord Bool.false) := by
    simpa only [Fin.val_zero,Nat.zero_mul,if_true] using read_cell (selected 0)
  have second : (dot.mem "vbmm_2" 16384).read .bf16=value16 zero16 := by
    simpa only [show ((1 : Fin 2).val)=1 by decide,Nat.one_mul,
      Nat.one_ne_zero,if_false] using read_cell (selected 1)
  obtain ⟨summed, sTrace, sumWord⟩ :=
    runHeads 262144 (by decide) rest dot b (by decide +kernel) (by decide +kernel) first second
  obtain ⟨out, oTrace, outWord⟩ :=
    runOutput 262144 (by decide) rest summed b (by decide +kernel) (by decide +kernel) sumWord
  refine ⟨out, ?_, outWord⟩
  simpa only [oldValueProgram,oldForwardCausalProbabilityPrefix,oldForwardCausalScorePrefix,List.append_assoc]
    using pTrace.concat (dotTrace.concat (sTrace.concat oTrace))

#axiomsClean runHeads
#axiomsClean runOutput
#axiomsClean oldValue_execution
end
end VeriTile.Triton.FP.BaddbmmMask
