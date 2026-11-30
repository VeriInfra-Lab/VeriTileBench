import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewRegularBackward
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientMaskGradientWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

attribute [local irreducible] ComputeKernel.surfaceBody profile newGradientMaskGradientRun newGradientScoreGradRoundRun

def newRegularGradientPrefix : List ComputeStmt :=
  newRegularBackwardPrefix ++ (newGradientMaskGradient.surfaceBody ++ newGradientScoreGradRound.surfaceBody)

theorem newRegular_gradient_conversion (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier) (seed : Fin 128)
    (incoming : ∀ (g : Fin 2) (q k : Fin 128), (s.mem "candidate_vsoftmax_backward_data" (g.val*16384+q.val*128+k.val)).read .real =
      value32 (RegularGradient.raw Bool.true seed g q k))
    (wanted : Fin 2 → Fin 128 → Fin 128 → Prop)
    (zero : ∀ g q k, wanted g q k → RegularGradient.raw Bool.true seed g q k=zero32) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) (newGradientMaskGradient.surfaceBody ++ newGradientScoreGradRound.surfaceBody) s t ∧
      (∀ (g : Fin 2) (q k : Fin 128), wanted g q k →
        (t.mem "candidate_vto_copy_3" (g.val*16384+q.val*128+k.val)).read .bf16=value16
          (zero16)) ∧ KeyInputFrame s t := by
  let M := profile Bool.false rest
  have firstSafe : Safety.traceSafeList M (regularDerivativeBounds hasSum) (newGradientMaskGradientWidth 524288).surfaceBody s :=
    newGradientMaskGradient_safe 524288 Bool.false rest s (regularDerivativeBounds hasSum) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  obtain ⟨middle,first,firstEq⟩ := captureTrace (newGradientMaskGradientRun 524288 Bool.false rest s) firstSafe
  have lastSafe : Safety.traceSafeList M (regularDerivativeBounds hasSum) (newGradientScoreGradRoundWidth 524288).surfaceBody middle :=
    newGradientScoreGradRound_safe 524288 Bool.false rest middle (regularDerivativeBounds hasSum) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  obtain ⟨out,last,lastEq⟩ := captureTrace (newGradientScoreGradRoundRun 524288 Bool.false rest middle) lastSafe
  refine ⟨out,first.concat last,?_,?_⟩
  · intro g q k selected
    let i := g.val*16384+q.val*128+k.val
    have hi : i<524288 := by dsimp [i]; have hg:=g.isLt; have hq:=q.isLt; have hk:=k.isLt; omega
    have mi := congrArg (fun t : State Carrier => (t.mem "candidate_vmasked_fill_1" i).read .real) firstEq
    have oi := congrArg (fun t : State Carrier => (t.mem "candidate_vto_copy_3" i).read .bf16) lastEq
    have z := (incoming g q k).trans (congrArg value32 (zero g q k selected))
    have w := mi.trans (read_cell (d:=.real) (newGradientMaskGradient_word 524288 i hi hi rest s z))
    have narrowed : FP.cast .bf16 .ieeeValue zero32=zero16 := by decide +kernel
    exact oi.trans ((read_cell (d:=.bf16) (newGradientScoreGradRound_word 524288 i hi hi rest middle _ w)).trans
      (congrArg value16 narrowed))
  · intro r input i
    have t := congrArg (fun t : State Carrier => t.mem r i) lastEq
    have m := congrArg (fun t : State Carrier => t.mem r i) firstEq
    exact t.trans ((newGradientScoreGradRound_frame 524288 Bool.false rest middle r i (Or.inl
      (key_input_ne input (by decide)))).trans (m.trans
      (newGradientMaskGradient_frame 524288 Bool.false rest s r i (Or.inl (key_input_ne input (by decide))))))

theorem newRegular_gradients (hasSum : Bool) (rest : Algebra Carrier) (seed : Fin 128)
    (wanted : Fin 2 → Fin 128 → Fin 128 → Prop)
    (zero : ∀ g q k, wanted g q k → RegularGradient.raw Bool.true seed g q k=zero32) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) newRegularGradientPrefix (uniformGradState seed.val) t ∧
      (∀ (g : Fin 2) (q k : Fin 128), wanted g q k →
        (t.mem "candidate_vto_copy_3" (g.val*16384+q.val*128+k.val)).read .bf16=value16
          (zero16)) ∧ KeyInputFrame (uniformGradState seed.val) t := by
  obtain ⟨grad,head,values,inputs⟩ := newRegular_backward hasSum rest (uniformGradState seed.val) seed
    (uniform_score_inputs seed.val) (uniform_value_input seed.val) (uniform_grad_input seed.val)
  obtain ⟨out,tail,words,preserved⟩ := newRegular_gradient_conversion hasSum rest grad seed values wanted zero
  exact ⟨out,head.concat tail,words,inputs.trans preserved⟩

#axiomsClean newRegular_gradient_conversion
#axiomsClean newRegular_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
