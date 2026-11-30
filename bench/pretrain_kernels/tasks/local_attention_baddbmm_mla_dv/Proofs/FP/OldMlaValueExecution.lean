import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardCausalProbabilitiesCaptured
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaValueEndDotWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaReturn

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 zero16)
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

attribute [local irreducible] profile ComputeKernel.surfaceBody

theorem oldMlaValueReturn_origin (n : Nat) (pos : 0<n) (rest : Algebra Carrier) (s : State Carrier) :
    (oldMlaValueReturnRun n Bool.true rest s).val.mem "out" 0=
      Cell.mk .bf16 ((s.mem "vbmm_2" 0).read .bf16) := by
  simpa only [Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add] using
    oldMlaValueReturn_cell n Bool.true rest s ⟨0,pos⟩

attribute [local irreducible] oldMlaValueReturnRun

theorem oldMlaValue_execution (rest : Algebra Carrier) (s : State Carrier) (inputs : ForwardInputs s) :
    ∃ t, Trace (profile Bool.true rest) (valueBounds Bool.true) oldMlaValueProgram s t ∧
      t.mem "out" 0=Cell.mk .bf16 (value16 (resultWord Bool.false)) := by
  let M := profile Bool.true rest
  let b := valueBounds Bool.true
  obtain ⟨p,pTrace,pWords,vWord⟩ := oldMlaForward_causal_probabilities rest s inputs
  obtain ⟨dot,dotTrace,_,dotCell⟩ := oldMlaValueEndDot_execution Bool.true rest p b
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have selected (g : Fin 2) :
      dot.mem "vbmm_2" (g.val*16384)=
        Cell.mk .bf16 (value16 (if g.val=0 then resultWord Bool.false else zero16)) := by
    have below : g.val<8 := g.isLt.trans_le (by decide)
    let G : Fin 8 := ⟨g.val,below⟩
    have p0 (q : Fin 128) : (p.mem "vto_copy_1" (g.val*16384+q.val*128)).read .bf16 =
        value16 (Causal.prob Bool.false q 0) := by
      simpa only [G,Fin.val_zero,Nat.add_zero] using pWords G q 0
    have h := (dotCell g.val below (0,0,PUnit.unit)).trans
      (oldMlaValueEndDot_output rest p g p0 vWord)
    simpa only [dotOffset,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using h
  have first : (dot.mem "vbmm_2" 0).read .bf16=value16 (resultWord Bool.false) := by
    simpa only [Fin.val_zero,Nat.zero_mul,if_true] using read_cell (selected 0)
  let out := oldMlaValueReturnRun 131072 Bool.true rest dot
  have oTrace : Trace M b oldMlaValueReturn.surfaceBody dot out.val :=
    ⟨out.property,oldMlaValueReturn_safe 131072 Bool.true rest dot b
      (by decide +kernel) (by decide +kernel)⟩
  refine ⟨out.val,?_,?_⟩
  · simpa only [oldMlaValueProgram,oldMlaForwardCausalProbabilityPrefix,oldMlaForwardCausalScorePrefix,List.append_assoc]
      using pTrace.concat (dotTrace.concat oTrace)
  · exact (oldMlaValueReturn_origin 131072 (by decide) rest dot).trans
      (congrArg (Cell.mk .bf16) first)

#axiomsClean oldMlaValue_execution
end
end VeriTile.Triton.FP.BaddbmmMask
