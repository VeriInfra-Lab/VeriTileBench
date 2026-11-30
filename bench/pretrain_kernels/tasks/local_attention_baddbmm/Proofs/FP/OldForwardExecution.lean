import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardProbabilitiesSplit
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardEndDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapReturn

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldForwardReturn_origin (n : Nat) (pos : 0<n)
    (rest : Algebra Carrier) (s : State Carrier) :
    (oldForwardReturnRun n Bool.false rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "vbmm_1" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    oldForwardReturn_cell n Bool.false rest s ⟨0,pos⟩

attribute [local irreducible] oldForwardReturnRun

private theorem runOutput (n : Nat) (pos : 0 < n) (fit : n ≤ 524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (word : (s.mem "vbmm_1" 0).read .bf16 = value16 (resultWord Bool.false)) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) (oldForwardReturnWidth n).surfaceBody s t ∧
      t.mem "out" 0 = Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let next := oldForwardReturnRun n Bool.false rest s
  have safe := oldForwardReturn_safe n Bool.false rest s (forwardBounds Bool.false)
    (fit.trans (by decide +kernel)) (by decide +kernel)
  exact ⟨next.val, ⟨next.property, safe⟩,
    (oldForwardReturn_origin n pos rest s).trans (congrArg (Cell.mk .bf16) word)⟩

theorem oldForward_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.false rest) (forwardBounds Bool.false) oldForwardProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let b := forwardBounds Bool.false
  obtain ⟨p,pTrace,pWord,vWord⟩ := oldForward_probabilities rest s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := oldForwardEndDot_execution Bool.false rest p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have prob (k : Fin 128) : (p.mem "vto_copy_1" k.val).read .bf16 =
      value16 (probabilityAt Bool.false k.val) := by
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWord 0 k
  have c := (dotCell 0 (by decide) (0,0,PUnit.unit)).trans
    (oldForwardEndDot_word rest p prob vWord)
  have dotOut : (dot.mem "vbmm_1" 0).read .bf16=value16 (resultWord Bool.false) :=
    read_cell c
  obtain ⟨out, outTrace, outWord⟩ := runOutput 524288 (by decide) (Nat.le_refl _) rest dot dotOut
  refine ⟨out, ?_, outWord⟩
  simpa only [oldForwardProgram,oldForwardProbabilityPrefix,oldForwardScorePrefix,
    oldRegularCausalScorePrefix,
    oldForwardReturn,List.append_assoc] using pTrace.concat (dotTrace.concat outTrace)

#axiomsClean runOutput
#axiomsClean oldForward_execution
end
end VeriTile.Triton.FP.BaddbmmMask
