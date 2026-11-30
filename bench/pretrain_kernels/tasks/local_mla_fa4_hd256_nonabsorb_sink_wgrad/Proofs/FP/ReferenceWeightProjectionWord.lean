import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.ReferenceWeightPreparedReading
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjectionWord

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceWeightProjection (prepare axes_ready evaluate)

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev limits := WitnessInput.bounds

attribute [local irreducible] prepare evaluate in
private theorem execute_at (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (row : 0 < rows) (col : 0 < cols) (rowFit : rows ≤ 3584) (colFit : cols ≤ 256)
    (known : s.mem "vcat_5" 0 = nan) :
    ∃ t, Trace (model rest) limits (ReferenceWeightProjection.code rows cols).surfaceBody s t ∧
      t.mem "vmm_6" 0 = nan := by
  let p := prepare rest rows cols s
  let axes := axes_ready rest rows cols s
  let t := evaluate rest rows cols p.val axes
  have first : Trace (model rest) limits (ReferenceWeightProjection.axesCode rows cols) s p.val :=
    ⟨p.property, ReferenceWeightProjection.prepare_safe rest rows cols s limits⟩
  have second : Trace (model rest) limits (ReferenceWeightProjection.bodyCode rows cols) p.val t.val :=
    ⟨t.property, ReferenceWeightProjection.evaluate_safe rest rows cols p.val axes limits rowFit colFit
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have run := pin (first.concat second) (ReferenceWeightProjection.partition rows cols).symm
  have word : t.val.mem "vmm_6" 0 = nan :=
    ReferenceWeightPreparedReading.word rest rows cols s row col colFit known
  exact ⟨t.val, run, word⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vcat_5" 0 = nan) :
    ∃ t, Trace (model rest) limits ((Kernels.original.surfaceBody.drop 388).take 8) s t ∧
      t.mem "vmm_6" 0 = nan := by
  obtain ⟨t, ran, written⟩ := execute_at rest 3584 256 s (by decide) (by decide)
    (Nat.le_refl _) (Nat.le_refl _) known
  exact ⟨t, pin ran ReferenceWeightProjection.code_exact, written⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWeightProjectionWord
