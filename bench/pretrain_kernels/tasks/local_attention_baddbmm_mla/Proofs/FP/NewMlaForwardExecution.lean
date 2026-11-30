import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.NewMlaForwardEndDotWord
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

theorem newMlaForwardReturn_origin (n : Nat) (pos : 0<n)
    (rest : Algebra Carrier) (s : State Carrier) :
    (newMlaForwardReturnRun n Bool.true rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "candidate_vbmm" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    newMlaForwardReturn_cell n Bool.true rest s ⟨0,pos⟩

attribute [local irreducible] newMlaForwardReturnRun

theorem newMlaForward_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (forwardBounds Bool.true) newMlaForwardProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.true)) := by
  let M := profile Bool.true rest
  let b := forwardBounds Bool.true
  obtain ⟨p,pTrace,pWord,vWord⟩ := newMlaForward_probabilities rest s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := newMlaForwardEndDot_execution Bool.true rest p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let out := newMlaForwardReturnRun 131072 Bool.true rest dot
  have outTrace : Trace M b newMlaForwardReturn.surfaceBody dot out.val :=
    ⟨out.property,newMlaForwardReturn_safe 131072 Bool.true rest dot b
      (by decide +kernel) (by decide +kernel)⟩
  have prob (k : Fin 128) : (p.mem "candidate_vto_copy_1" k.val).read .bf16 =
      value16 (probabilityAt Bool.true k.val) := by
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using pWord 0 k
  have c := (dotCell 0 (by decide) (0,0,PUnit.unit)).trans
    (newMlaForwardEndDot_word rest p prob vWord)
  have dotOut : (dot.mem "candidate_vbmm" 0).read .bf16=value16 (resultWord Bool.true) :=
    read_cell c
  refine ⟨out.val,?_,?_⟩
  · simpa only [newMlaForwardProgram,newMlaForwardProbabilityPrefix,newMlaForwardScorePrefix,List.append_assoc]
      using pTrace.concat (dotTrace.concat outTrace)
  · exact (newMlaForwardReturn_origin 131072 (by decide) rest dot).trans
      (congrArg (Cell.mk .bf16) dotOut)

#axiomsClean newMlaForward_execution
end
end VeriTile.Triton.FP.BaddbmmMask
