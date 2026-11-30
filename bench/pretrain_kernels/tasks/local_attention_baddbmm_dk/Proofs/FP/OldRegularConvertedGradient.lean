import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldRegularBackward
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientScoreGradRoundWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientScoreGradScaleWord
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CaptureTrace

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

attribute [local irreducible] ComputeKernel.surfaceBody profile oldGradientScoreGradRoundRun oldGradientScoreGradScaleRun

def oldRegularGradientPrefix : List ComputeStmt :=
  oldRegularBackwardPrefix ++ (oldGradientScoreGradRound.surfaceBody ++ oldGradientScoreGradScale.surfaceBody)

theorem oldRegular_gradient_conversion (hasSum : Bool) (rest : Algebra Carrier) (s : State Carrier) (seed : Fin 128)
    (incoming : ∀ (g : Fin 2) (q k : Fin 128), (s.mem "vsoftmax_backward_data" (g.val*16384+q.val*128+k.val)).read .real =
      value32 (RegularGradient.raw Bool.false seed g q k)) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) (oldGradientScoreGradRound.surfaceBody ++ oldGradientScoreGradScale.surfaceBody) s t ∧
      (∀ (g : Fin 2) (q k : Fin 128),
        (t.mem "vmul_1" (g.val*16384+q.val*128+k.val)).read .bf16=value16
          (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue (RegularGradient.raw Bool.false seed g q k))
          (FP.cast .bf16 .ieeeValue (scaleWord Bool.false)))) ∧ KeyInputFrame s t := by
  let M := profile Bool.false rest
  have firstSafe : Safety.traceSafeList M (regularDerivativeBounds hasSum) (oldGradientScoreGradRoundWidth 524288).surfaceBody s :=
    oldGradientScoreGradRound_safe 524288 Bool.false rest s (regularDerivativeBounds hasSum) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  obtain ⟨middle,first,firstEq⟩ := captureTrace (oldGradientScoreGradRoundRun 524288 Bool.false rest s) firstSafe
  have lastSafe : Safety.traceSafeList M (regularDerivativeBounds hasSum) (oldGradientScoreGradScaleWidth 524288).surfaceBody middle :=
    oldGradientScoreGradScale_safe 524288 Bool.false rest middle (regularDerivativeBounds hasSum) (by cases hasSum <;> decide +kernel) (by cases hasSum <;> decide +kernel)
  obtain ⟨out,last,lastEq⟩ := captureTrace (oldGradientScoreGradScaleRun 524288 Bool.false rest middle) lastSafe
  refine ⟨out,first.concat last,?_,?_⟩
  · intro g q k
    let i := g.val*16384+q.val*128+k.val
    have hi : i<524288 := by dsimp [i]; have hg:=g.isLt; have hq:=q.isLt; have hk:=k.isLt; omega
    have mi := congrArg (fun t : State Carrier => (t.mem "vto_copy_3" i).read .bf16) firstEq
    have oi := congrArg (fun t : State Carrier => (t.mem "vmul_1" i).read .bf16) lastEq
    have w := mi.trans (read_cell (d:=.bf16) (oldGradientScoreGradRound_word 524288 i hi hi rest s _ (incoming g q k)))
    exact oi.trans (read_cell (d:=.bf16) (oldGradientScoreGradScale_word 524288 i hi hi rest middle _ w))
  · intro r input i
    have t := congrArg (fun t : State Carrier => t.mem r i) lastEq
    have m := congrArg (fun t : State Carrier => t.mem r i) firstEq
    exact t.trans ((oldGradientScoreGradScale_frame 524288 Bool.false rest middle r i (Or.inl
      (key_input_ne input (by decide)))).trans (m.trans
      (oldGradientScoreGradRound_frame 524288 Bool.false rest s r i (Or.inl (key_input_ne input (by decide))))))

theorem oldRegular_gradients (hasSum : Bool) (rest : Algebra Carrier) (seed : Fin 128) :
    ∃ t, Trace (profile Bool.false rest) (regularDerivativeBounds hasSum) oldRegularGradientPrefix (uniformGradState seed.val) t ∧
      (∀ (g : Fin 2) (q k : Fin 128),
        (t.mem "vmul_1" (g.val*16384+q.val*128+k.val)).read .bf16=value16
          (FP.mul .ieeeValue (FP.cast .bf16 .ieeeValue (RegularGradient.raw Bool.false seed g q k))
          (FP.cast .bf16 .ieeeValue (scaleWord Bool.false)))) ∧ KeyInputFrame (uniformGradState seed.val) t := by
  obtain ⟨grad,head,values,inputs⟩ := oldRegular_backward hasSum rest (uniformGradState seed.val) seed
    (uniform_score_inputs seed.val) (uniform_value_input seed.val) (uniform_grad_input seed.val)
  obtain ⟨out,tail,words,preserved⟩ := oldRegular_gradient_conversion hasSum rest grad seed values
  exact ⟨out,head.concat tail,words,inputs.trans preserved⟩

#axiomsClean oldRegular_gradient_conversion
#axiomsClean oldRegular_gradients
end
end VeriTile.Triton.FP.BaddbmmMask
