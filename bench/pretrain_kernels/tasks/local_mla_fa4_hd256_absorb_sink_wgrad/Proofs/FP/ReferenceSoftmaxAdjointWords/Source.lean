import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjointWords.Derivative
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceSoftmaxAdjointWords.Cast
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjointWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_sink_dsink
open local_mla_fa4_absorb_sink_dsink.ReferenceGradientSteps (Stage layout evaluate backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 700000

private abbrev body := SourceLayout.original
private abbrev slice (start count : Nat) := (body.drop start).take count

private theorem layout_join :
    slice 350 10 ++ slice 360 5 = slice 350 15 := rfl

attribute [local irreducible] evaluate in
private theorem differentiate (prim : Algebra Word) (s : State Word)
    (input : s.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend prim) BufferBounds.bounds (slice 350 10) s t ∧
      t.mem "vsoftmax_backward_data" 0 = fp (FP.Value.qNaN .fp32) :=
  ⟨_, ReferenceGradientSteps.execute prim .differentiate s,
    derivative_word prim s (layout .differentiate).rows (by decide) input⟩

attribute [local irreducible] evaluate in
private theorem cast_derivative (prim : Algebra Word) (s : State Word)
    (input : s.mem "vsoftmax_backward_data" 0 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend prim) BufferBounds.bounds (slice 360 5) s t ∧
      t.mem "vto_copy_26" 0 = bf (FP.Value.qNaN .bf16) :=
  ⟨_, ReferenceGradientSteps.execute prim .narrow s,
    narrow_word prim s (layout .narrow).rows (by decide) input⟩

theorem source_steps (prim : Algebra Word) (s : State Word)
    (input : s.mem "vsoftmax" 0 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend prim) BufferBounds.bounds (slice 350 15) s t ∧
      t.mem "vto_copy_26" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, first, derivative⟩ := differentiate prim s input
  obtain ⟨t, last, castWord⟩ := cast_derivative prim a derivative
  exact ⟨t, pin (first.concat last) layout_join, castWord⟩

#axiomsClean source_steps
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceSoftmaxAdjointWords
