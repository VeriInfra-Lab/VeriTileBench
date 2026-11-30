import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewForwardCausalProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dv.Proofs.FP.NewValueEndDotWord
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

theorem newValueReturn_origin (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (newValueReturnRun n Bool.false rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "candidate_vsum_1" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    newValueReturn_cell n Bool.false rest s ⟨0,pos⟩

attribute [local irreducible] newValueReturnRun

theorem newValueSumHeads_origin (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier)
    (first : (s.mem "candidate_vbmm_1" 0).read .bf16=value16 (resultWord Bool.true))
    (second : (s.mem "candidate_vbmm_1" 16384).read .bf16=value16 zero16) :
    (newValueSumHeadsRun n rest s).val.mem "candidate_vsum_1" 0=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  have c := newValueSumHeads_cell n rest s ⟨0,pos⟩
  rw [sumHeadsOrigin "candidate_vbmm_1" n pos s _ _ first second] at c
  have word : FP.add .ieeeValue (FP.add .ieeeValue zero16 (resultWord Bool.true)) zero16 =
      resultWord Bool.true := by decide +kernel
  rw [word] at c
  exact c

attribute [local irreducible] newValueSumHeadsRun valueRest

private theorem runHeads (n : Nat) (pos : 0 < n) (rest : Algebra Carrier) (s : State Carrier)
    (b : RegionName → Nat) (inputFit : 524288 ≤ b "candidate_vbmm_1")
    (outputFit : n ≤ b "candidate_vsum_1")
    (first : (s.mem "candidate_vbmm_1" 0).read .bf16 = value16 (resultWord Bool.true))
    (second : (s.mem "candidate_vbmm_1" 16384).read .bf16 = value16 zero16) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) b (newValueSumHeadsWidth n).surfaceBody s t ∧
      (t.mem "candidate_vsum_1" 0).read .bf16 = value16 (resultWord Bool.true) := by
  let next := newValueSumHeadsRun n rest s
  exact ⟨next.val, ⟨next.property, newValueSumHeads_safe n rest s b inputFit outputFit⟩,
    read_cell (newValueSumHeads_origin n pos rest s first second)⟩

private theorem runOutput (n : Nat) (pos : 0 < n) (rest : Algebra Carrier) (s : State Carrier)
    (b : RegionName → Nat) (inputFit : 262144 ≤ b "candidate_vsum_1") (outputFit : n ≤ b "out")
    (word : (s.mem "candidate_vsum_1" 0).read .bf16 = value16 (resultWord Bool.true)) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) b (newValueReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  let next := newValueReturnRun n Bool.false (valueRest rest) s
  exact ⟨next.val, ⟨next.property, newValueReturn_safe n Bool.false (valueRest rest) s b outputFit inputFit⟩,
    (newValueReturn_origin n pos (valueRest rest) s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem newValue_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false (valueRest rest)) (valueBounds Bool.false) newValueProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  let M := profile Bool.false (valueRest rest)
  let b := valueBounds Bool.false
  obtain ⟨p,pTrace,pWords,vWord⟩ := newForward_causal_probabilities (valueRest rest) s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := newValueEndDot_execution Bool.false (valueRest rest) p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have selected (g : Fin 2) :
      dot.mem "candidate_vbmm_1" (g.val*16384)=
        Cell.mk .bf16 (value16 (if g.val=0 then resultWord Bool.true else zero16)) := by
    have below : g.val<32 := g.isLt.trans_le (by decide)
    let G : Fin 32 := ⟨g.val,below⟩
    have p0 (q : Fin 128) : (p.mem "candidate_vto_copy_1" (g.val*16384+q.val*128)).read .bf16 =
        value16 (Causal.prob Bool.true q 0) := by
      simpa only [G,Fin.val_zero,Nat.add_zero] using pWords G q 0
    have h := (dotCell g.val below (0,0,PUnit.unit)).trans
      (newValueEndDot_output (valueRest rest) p g p0 vWord)
    simpa only [dotOffset,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using h
  have first : (dot.mem "candidate_vbmm_1" 0).read .bf16=value16 (resultWord Bool.true) := by
    simpa only [Fin.val_zero,Nat.zero_mul,if_true] using read_cell (selected 0)
  have second : (dot.mem "candidate_vbmm_1" 16384).read .bf16=value16 zero16 := by
    simpa only [show ((1 : Fin 2).val)=1 by decide,Nat.one_mul,
      Nat.one_ne_zero,if_false] using read_cell (selected 1)
  obtain ⟨summed, sTrace, sumWord⟩ :=
    runHeads 262144 (by decide) rest dot b (by decide +kernel) (by decide +kernel) first second
  obtain ⟨out, oTrace, outWord⟩ :=
    runOutput 262144 (by decide) rest summed b (by decide +kernel) (by decide +kernel) sumWord
  refine ⟨out, ?_, outWord⟩
  simpa only [newValueProgram,newForwardCausalProbabilityPrefix,newForwardCausalScorePrefix,List.append_assoc]
    using pTrace.concat (dotTrace.concat (sTrace.concat oTrace))

#axiomsClean runHeads
#axiomsClean runOutput
#axiomsClean newValue_execution
end
end VeriTile.Triton.FP.BaddbmmMask
