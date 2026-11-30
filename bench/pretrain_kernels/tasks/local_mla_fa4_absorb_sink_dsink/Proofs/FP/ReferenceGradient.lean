import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientObservation

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradient

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceGradientSteps (Stage layout backend evaluate)
open ReferenceGradientObservation (derivative_word narrow_word sum_word store_word)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000

private abbrev block (stage : Stage) :=
  (SourceLayout.original.drop (layout stage).offset).take (layout stage).count

private abbrev tail :=
  block .differentiate ++ (block .narrow ++ (block .sum ++ block .store))

private theorem partition : tail = SourceLayout.original.drop 350 := rfl

#axiomsClean partition

private theorem derivative_index : 128 < (264192 : Nat) := by decide +kernel

attribute [local irreducible] evaluate Kernels.original in
private theorem differentiate (rest : Algebra Word) (s : State Word)
    (prior : s.mem "vsoftmax" 128 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (block .differentiate) s t ∧
      t.mem "vsoftmax_backward_data" 128 = fp (FP.Value.qNaN .fp32) :=
  ⟨(evaluate rest 264192 .differentiate s).val, ReferenceGradientSteps.execute rest .differentiate s,
    derivative_word rest s 264192 derivative_index prior⟩

#axiomsClean differentiate

attribute [local irreducible] evaluate Kernels.original in
private theorem narrow (rest : Algebra Word) (s : State Word)
    (prior : s.mem "vsoftmax_backward_data" 128 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (block .narrow) s t ∧
      t.mem "vto_copy_26" 128 = bf (FP.Value.qNaN .bf16) :=
  ⟨(evaluate rest 264192 .narrow s).val, ReferenceGradientSteps.execute rest .narrow s,
    narrow_word rest s 264192 derivative_index prior⟩

#axiomsClean narrow

attribute [local irreducible] evaluate Kernels.original in
private theorem sum (rest : Algebra Word) (s : State Word)
    (prior : s.mem "vto_copy_26" 128 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (block .sum) s t ∧
      t.mem "vsum_1" 0 = bf (FP.Value.qNaN .bf16) :=
  ⟨(evaluate rest 8 .sum s).val, ReferenceGradientSteps.execute rest .sum s,
    sum_word rest s 8 (Nat.zero_lt_succ 7) prior⟩

#axiomsClean sum

attribute [local irreducible] evaluate Kernels.original in
private theorem store (rest : Algebra Word) (s : State Word)
    (prior : s.mem "vsum_1" 0 = bf (FP.Value.qNaN .bf16)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (block .store) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) :=
  ⟨(evaluate rest 8 .store s).val, ReferenceGradientSteps.execute rest .store s, store_word rest s prior⟩

#axiomsClean store

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (probability : s.mem "vsoftmax" 128 = fp (FP.Value.qNaN .fp32)) :
    ∃ t, Trace (backend rest) BufferBounds.bounds (SourceLayout.original.drop 350) s t ∧
      t.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  obtain ⟨a, derivative, d⟩ := differentiate rest s probability
  obtain ⟨b, castRun, narrowed⟩ := narrow rest a d
  obtain ⟨c, sumRun, total⟩ := sum rest b narrowed
  obtain ⟨t, storeRun, word⟩ := store rest c total
  have trace : Trace (backend rest) BufferBounds.bounds tail s t :=
    derivative.concat (castRun.concat (sumRun.concat storeRun))
  exact ⟨t, Eq.mp (congrArg (fun code => Trace (backend rest) BufferBounds.bounds code s t) partition) trace, word⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradient
