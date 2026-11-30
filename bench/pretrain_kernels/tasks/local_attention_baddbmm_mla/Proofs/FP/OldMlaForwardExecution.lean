import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.OldMlaForwardEndDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaReturn

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldMlaForwardReturn_origin (n : Nat) (pos : 0<n)
    (rest : Algebra Carrier) (s : State Carrier) :
    (oldMlaForwardReturnRun n Bool.true rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "vbmm_1" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    oldMlaForwardReturn_cell n Bool.true rest s ⟨0,pos⟩

attribute [local irreducible] oldMlaForwardReturnRun

theorem oldMlaForward_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (forwardBounds Bool.true) oldMlaForwardProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let M := profile Bool.true rest
  let b := forwardBounds Bool.true
  obtain ⟨p,pTrace,pWord,vWord⟩ := oldMlaForward_probabilities rest s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := oldMlaForwardEndDot_execution Bool.true rest p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let out := oldMlaForwardReturnRun 131072 Bool.true rest dot
  have outTrace : Trace M b oldMlaForwardReturn.surfaceBody dot out.val :=
    ⟨out.property,oldMlaForwardReturn_safe 131072 Bool.true rest dot b
      (by decide +kernel) (by decide +kernel)⟩
  have prob (k : Fin 128) : (p.mem "vto_copy_1" k.val).read .bf16 =
      value16 (probabilityAt Bool.false k.val) := by
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWord 0 k
  have c := (dotCell 0 (by decide) (0,0,PUnit.unit)).trans
    (oldMlaForwardEndDot_word rest p prob vWord)
  have dotOut : (dot.mem "vbmm_1" 0).read .bf16=value16 (resultWord Bool.false) :=
    read_cell c
  refine ⟨out.val,?_,?_⟩
  · simpa only [oldMlaForwardProgram,oldMlaForwardProbabilityPrefix,oldMlaForwardScorePrefix,List.append_assoc]
      using pTrace.concat (dotTrace.concat outTrace)
  · exact (oldMlaForwardReturn_origin 131072 (by decide) rest dot).trans
      (congrArg (Cell.mk .bf16) dotOut)

#axiomsClean oldMlaForward_execution
end
end VeriTile.Triton.FP.BaddbmmMask
