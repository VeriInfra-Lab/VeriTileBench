import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceGradientTail
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.HeadJoinReplay
open VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceFrontSource (targetBody limits slice)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 9100000

private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev machine (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))

private theorem stitch {M : Algebra Word} {a b c : State Word} (start front next : Nat)
    (first : Trace M limits (slice targetBody start front) a b)
    (second : Trace M limits (slice targetBody (start + front) next) b c) :
    Trace M limits (slice targetBody start (front + next)) a c := by
  have source : slice targetBody start front ++ slice targetBody (start + front) next =
      slice targetBody start (front + next) := by
    simpa only [slice, List.drop_drop, Nat.add_comm start front] using
      (List.take_add (l := targetBody.drop start) (i := front) (j := next)).symm
  exact pin (first.concat second) source

private theorem preserve {M : Algebra Word} {start width : Nat} {s t : State Word}
    {r : RegionName} {cell : Cell Word} (ran : Trace M limits (slice targetBody start width) s t)
    (known : s.mem r 0 = cell) (frame : (slice targetBody start width).all (avoids r) = Bool.true) :
    t.mem r 0 = cell :=
  (preserved M r 0 _ frame s t ran.ran).trans known

private theorem splitTrace {M : Algebra Word} {b : RegionName → Nat}
    {a c : List ComputeStmt} {s t : State Word} (both : Trace M b (a ++ c) s t) :
    ∃ middle, Trace M b a s middle ∧ Trace M b c middle t := by
  have ran := both.ran
  rw [run_append] at ran
  have safe := both.safe
  rw [Safety.traceSafeList_append] at safe
  cases first : run M a s with
  | none => simp [first] at ran
  | some middle => exact ⟨middle, ⟨first, safe.1⟩, ⟨by simpa [first] using ran, safe.2 middle first⟩⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (arrived : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 363 120) s t ∧ t.mem "vcat_4" 0 = nan := by
  obtain ⟨z, both, _⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceGradientTail.execute rest s arrived
  have layout : slice targetBody 363 110 ++ slice targetBody 473 189 = slice targetBody 363 299 := by
    unfold slice
    rw [← List.drop_drop (i := 110) (j := 363), ← List.take_add]
  obtain ⟨c, initialRun, _⟩ := splitTrace (layout.symm ▸ both)
  obtain ⟨d, joined, known⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage473.execute_nan rest c
    (preserve initialRun arrived (by decide +kernel))
  obtain ⟨t, last⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage478.execute rest d
  exact ⟨t, stitch 363 115 5 (stitch 363 110 5 initialRun joined) last,
    preserve last known (by decide +kernel)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.HeadJoinReplay
