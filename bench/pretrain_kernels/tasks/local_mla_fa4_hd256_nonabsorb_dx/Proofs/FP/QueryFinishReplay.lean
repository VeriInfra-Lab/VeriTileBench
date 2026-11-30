import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceGradientTail
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryFinishReplay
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

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
private theorem query_preparation (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 575 79) s t := by
  obtain ⟨p583, ran575⟩ := ReferenceMatrix.QueryHead.execute rest s
  obtain ⟨p588, ran583⟩ := ReferenceDense.Stage583.execute rest p583
  have through588 := stitch 575 8 5 ran575 ran583
  obtain ⟨p593, ran588⟩ := ReferenceDense.Stage588.execute rest p588
  have through593 := stitch 575 13 5 through588 ran588
  obtain ⟨p598, ran593⟩ := ReferenceDense.Stage593.execute rest p593
  have through598 := stitch 575 18 5 through593 ran593
  obtain ⟨p603, ran598⟩ := ReferenceDense.Stage598.execute rest p598
  have through603 := stitch 575 23 5 through598 ran598
  obtain ⟨p609, ran603⟩ := ReferenceDense.Stage603.execute rest p603
  have through609 := stitch 575 28 6 through603 ran603
  obtain ⟨p614, ran609⟩ := ReferenceDense.Stage609.execute rest p609
  have through614 := stitch 575 34 5 through609 ran609
  obtain ⟨p619, ran614⟩ := ReferenceDense.Stage614.execute rest p614
  have through619 := stitch 575 39 5 through614 ran614
  obtain ⟨p624, ran619⟩ := ReferenceDense.Stage619.execute rest p619
  have through624 := stitch 575 44 5 through619 ran619
  obtain ⟨p629, ran624⟩ := ReferenceDense.Stage624.execute rest p624
  have through629 := stitch 575 49 5 through624 ran624
  obtain ⟨p634, ran629⟩ := ReferenceDense.Stage629.execute rest p629
  have through634 := stitch 575 54 5 through629 ran629
  obtain ⟨p639, ran634⟩ := ReferenceDense.Stage634.execute rest p634
  have through639 := stitch 575 59 5 through634 ran634
  obtain ⟨p644, ran639⟩ := ReferenceDense.Stage639.execute rest p639
  have through644 := stitch 575 64 5 through639 ran639
  obtain ⟨p649, ran644⟩ := ReferenceDense.Stage644.execute rest p644
  have through649 := stitch 575 69 5 through644 ran644
  obtain ⟨p654, ran649⟩ := ReferenceDense.Stage649.execute rest p649
  have through654 := stitch 575 74 5 through649 ran649
  exact ⟨p654, through654⟩

theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vmm_7" 0 = nan) :
    ∃ t, Trace (arithmetic (Arithmetic.withBf16Add rest)) limits (slice targetBody 575 96) s t ∧
      t.mem "out" 0 = nan := by
  let op := Arithmetic.withBf16Add rest
  obtain ⟨a, prepared⟩ := query_preparation op s
  obtain ⟨b, projected⟩ := ReferenceMatrix.InputFromQuery.execute op a
  have query := stitch 575 79 8 prepared projected
  obtain ⟨t, stored, observed⟩ := OutputStore.original rest b (preserve query known (by decide +kernel))
  have write : Trace (arithmetic op) limits (slice targetBody 662 9) b t := stored
  exact ⟨t, stitch 575 87 9 query write, observed⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.QueryFinishReplay
