import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RunPostcondition
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularPublishedDP
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientSoftmaxGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradRows

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

attribute [local irreducible] ComputeKernel.surfaceBody profile newGradientSoftmaxGradientRun

def newRegularBackwardPrefix : List ComputeStmt :=
  newRegularPublishedPrefix ++ newGradientSoftmaxGradient.surfaceBody

private theorem newRegular_backward_selected (rest : Algebra Carrier) (s : State Carrier)
    (seed : Fin 128) (g : Fin 2) (q k : Fin 128)
    (probs : ∀ j : Fin 128, (s.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val)).read .real =
      value32 (KeyGradient.probability32 Bool.true q j))
    (dp : ∀ j : Fin 128, (s.mem "candidate_vto_copy_2" (g.val*16384+q.val*128+j.val)).read .real =
      value32 (RegularUniform.upstreamFP32 seed g q j)) :
    ((newGradientSoftmaxGradientRun 524288 (profile Bool.false rest) s).val.mem "candidate_vsoftmax_backward_data" (g.val*16384+q.val*128+k.val)).read .real =
      value32 (RegularGradient.raw Bool.true seed g q k) := by
  let group : Fin 32 := ⟨g.val,by have hg:=g.isLt; omega⟩
  exact read_cell (d:=.real) (newGradientSoftmaxGradient_row_word 524288 (by decide) rest s group q k
    (RegularUniform.upstreamFP32 seed g q) (RegularGradient.inner Bool.true seed g q) probs dp rfl)

private theorem newRegularBackward_safe (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier) :
    Safety.traceSafeList (profile Bool.false rest) (regularDerivativeBounds hasSum)
      (newGradientSoftmaxGradientWidth 524288).surfaceBody s :=
  newGradientSoftmaxGradient_safe 524288 (profile Bool.false rest) s (regularDerivativeBounds hasSum)
    (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)

private theorem newRegularBackward_frame (rest : Algebra Carrier) (s : State Carrier) :
    KeyInputFrame s (newGradientSoftmaxGradientRun 524288 (profile Bool.false rest) s).val := by
  intro r input i
  exact newGradientSoftmaxGradient_frame 524288 (profile Bool.false rest) s r i
    (Or.inl (key_input_ne input (by decide)))

theorem newRegular_backward (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier)
    (seed : Fin 128) (inputs : RegularScoreInputs s)
    (allValues : ∀ i, (s.mem "input2" i).read .bf16=value16 one16)
    (upstream : ∀ i, (s.mem "input3" i).read .bf16=value16 (regularGradInput seed.val i)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) newRegularBackwardPrefix s t ∧
      (∀ (g : Fin 2) (q k : Fin 128), (t.mem "candidate_vsoftmax_backward_data" (g.val*16384+q.val*128+k.val)).read .real =
        value32 (RegularGradient.raw Bool.true seed g q k)) ∧ KeyInputFrame s t := by
  let M := profile Bool.false rest
  obtain ⟨wide,head,probs,dp,pFrame⟩ := newRegular_published_dp hasSum rest s seed inputs allValues upstream
  obtain ⟨grad,tail,words,preserved⟩ :=
    run_with_postcondition (newGradientSoftmaxGradientRun 524288 M wide)
      (newRegularBackward_safe hasSum rest wide) (fun t =>
        (∀ (g : Fin 2) (q k : Fin 128), (t.mem "candidate_vsoftmax_backward_data" (g.val*16384+q.val*128+k.val)).read .real =
          value32 (RegularGradient.raw Bool.true seed g q k)) ∧ KeyInputFrame wide t)
      ⟨fun g q k=>newRegular_backward_selected rest wide seed g q k (probs g q) (dp g q),
        newRegularBackward_frame rest wide⟩
  exact ⟨grad,head.concat tail,words,pFrame.trans preserved⟩

#axiomsClean newRegular_backward
end
end VeriTile.Triton.FP.BaddbmmMask
