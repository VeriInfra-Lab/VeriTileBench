import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularProbabilities
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientUniformDotSeed
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientScoreGradWidenWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

attribute [local irreducible] ComputeKernel.surfaceBody profile newGradientScoreGradWidenRun

def newRegularPublishedPrefix : List ComputeStmt :=
  newRegularProbabilityPrefix ++ (newGradientScoreGradDot.surfaceBody ++ newGradientScoreGradWiden.surfaceBody)

theorem newRegular_published_dp (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier) (seed : Fin 128)
    (inputs : RegularScoreInputs s)
    (allValues : ∀ i, (s.mem "input2" i).read .bf16=value16 one16)
    (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (regularGradInput seed.val i)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) newRegularPublishedPrefix s t ∧
      (∀ (g : Fin 2) (q k : Fin 128), (t.mem "candidate_vsoftmax" (g.val*16384+q.val*128+k.val)).read .real =
        value32 (KeyGradient.probability32 Bool.true q k)) ∧
      (∀ (g : Fin 2) (q k : Fin 128), (t.mem "candidate_vto_copy_2" (g.val*16384+q.val*128+k.val)).read .real =
        value32 (RegularUniform.upstreamFP32 seed g q k)) ∧ KeyInputFrame s t := by
  let M := profile Bool.false rest
  obtain ⟨prob,pTrace,pWords,pFrame⟩ := newRegular_probabilities hasSum rest s inputs
  obtain ⟨dot,dTrace,dFrame,dCells⟩ := newGradientScoreGradDot_execution Bool.false rest prob (regularDerivativeBounds hasSum)
    (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  have seedRead (i : Nat) : (prob.mem "input3" i).read .bf16=value16 (regularGradInput seed.val i) := by
    rw [pFrame "input3" (by decide) i]
    exact upstream i
  have valueRead (i : Nat) : (prob.mem "input2" i).read .bf16=value16 one16 := by
    rw [pFrame "input2" (by decide) i]
    exact allValues i
  have gradBF (g : Fin 2) (q k : Fin 128) :
      (dot.mem "candidate_vbmm_1" (g.val*16384+q.val*128+k.val)).read .bf16=value16 (RegularUniform.upstreamBF16 seed g q k) := by
    have gBound : g.val<32 := by have hg:=g.isLt; omega
    have w := (dCells g.val gBound (q,k,PUnit.unit)).trans
      (newGradientScoreGradDot_uniform_word rest prob seed g q k seedRead valueRead)
    have addr : dotOffset g.val (q,k,PUnit.unit)=g.val*16384+q.val*128+k.val := rfl
    rw [addr] at w
    exact read_cell (d:=.bf16) w
  have wSafe : Safety.traceSafeList M (regularDerivativeBounds hasSum) (newGradientScoreGradWidenWidth 524288).surfaceBody dot :=
    newGradientScoreGradWiden_safe 524288 Bool.false rest dot (regularDerivativeBounds hasSum) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  obtain ⟨wide,wTrace,wEq⟩ := captureTrace (newGradientScoreGradWidenRun 524288 Bool.false rest dot) wSafe
  refine ⟨wide,pTrace.concat (dTrace.concat wTrace),?_,?_,?_⟩
  · intro g q k
    let i := g.val*16384+q.val*128+k.val
    have same := congrArg (fun t : State Carrier => t.mem "candidate_vsoftmax" i) wEq
    have h := same.trans (newGradientScoreGradWiden_frame 524288 Bool.false rest dot "candidate_vsoftmax" i (Or.inl (by decide)))
    have d := h.trans (dFrame "candidate_vsoftmax" i (Or.inl (by decide)))
    calc
      (wide.mem "candidate_vsoftmax" i).read .real = (prob.mem "candidate_vsoftmax" i).read .real :=
        congrArg (Cell.read .real) d
      _ = _ := pWords ⟨g.val,by have hg:=g.isLt; omega⟩ q k
  · intro g q k
    let i := g.val*16384+q.val*128+k.val
    have within : i<524288 := by dsimp [i]; have hg:=g.isLt; have hq:=q.isLt; have hk:=k.isLt; omega
    have read := congrArg (fun t : State Carrier => (t.mem "candidate_vto_copy_2" i).read .real) wEq
    have w := read_cell (d:=.real) (newGradientScoreGradWiden_word 524288 i within within rest dot _ (gradBF g q k))
    exact read.trans (w.trans (congrArg value32 (RegularUniform.seed_widen seed g q k)))
  · intro r input i
    have eq := congrArg (fun t : State Carrier => t.mem r i) wEq
    have w := newGradientScoreGradWiden_frame 524288 Bool.false rest dot r i (Or.inl (key_input_ne input (by decide)))
    have d := dFrame r i (Or.inl (key_input_ne input (by decide)))
    exact eq.trans (w.trans (d.trans (pFrame r input i)))

#axiomsClean newRegular_published_dp
end
end VeriTile.Triton.FP.BaddbmmMask
