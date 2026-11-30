import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceTail
namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyNormalizationReplay

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_nonabsorb_dx
open local_mla_fa4_te_rope_nonabsorb_fwd
open local_mla_fa4_te_rope_nonabsorb_wgrad
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (primitive)
open local_mla_fa4_hd256_absorb_dx.Arithmetic (withBf16Add withBf16Negate)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 42000
set_option maxHeartbeats 20000000

private abbrev body := local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original.surfaceBody
private abbrev slice (start count : Nat) := (body.drop start).take count
private abbrev caps := local_mla_fa4_te_rope_nonabsorb_dx.BufferBounds.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

private theorem stitch {M : Algebra Word} {a b c : State Word} (start front next : Nat)
    (first : Trace M caps (slice start front) a b)
    (second : Trace M caps (slice (start+front) next) b c) :
    Trace M caps (slice start (front+next)) a c := by
  have source : slice start front ++ slice (start+front) next = slice start (front+next) := by
    simpa only [slice, List.drop_drop, Nat.add_comm start front] using
      (List.take_add (l := body.drop start) (i := front) (j := next)).symm
  exact pin (first.concat second) source

private theorem retain {M : Algebra Word} {start width : Nat} {s t : State Word}
    {r : RegionName} {cell : Cell Word} (ran : Trace M caps (slice start width) s t)
    (data : s.mem r 0 = cell) (frame : (slice start width).all (avoids r) = Bool.true) :
    t.mem r 0 = cell :=
  (preserved M r 0 _ frame s t ran.ran).trans data


theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (arithmetic rest) caps (slice 560 84) s t ∧ t.mem "vmm_7" 0 = nan := by
  let M := FP.FA4Shape.withBf16Sums (local_mla_fa4_absorb_sink_dsink.ReferenceOutput.primitive (withKeyWidth rest))
  obtain ⟨z565, step560, word565⟩ := ReferenceDense.Stage560.execute_nan M s known
  have through565 := step560
  obtain ⟨z570, step565, word570⟩ := ReferenceDense.Stage565.execute_nan M z565 word565
  have through570 := stitch 560 5 5 through565 step565
  obtain ⟨z575, step570⟩ := ReferenceDense.Stage570.execute M z570
  have through575 := stitch 560 10 5 through570 step570
  have latent := retain step570 word570 (by decide +kernel)
  obtain ⟨z580, step575, word580⟩ := ReferenceDense.Stage575.execute_nan M z575 latent
  have through580 := stitch 560 15 5 through575 step575
  obtain ⟨z586, step580⟩ := ReferenceDense.Stage580.execute M z580
  have through586 := stitch 560 20 6 through580 step580
  obtain ⟨z591, step586⟩ := ReferenceDense.Stage586.execute M z586
  have through591 := stitch 560 26 5 through586 step586
  obtain ⟨z596, step591⟩ := ReferenceDense.Stage591.execute M z591
  have through596 := stitch 560 31 5 through591 step591
  obtain ⟨z601, step596⟩ := ReferenceDense.Stage596.execute M z596
  have through601 := stitch 560 36 5 through596 step596
  obtain ⟨z606, step601⟩ := ReferenceDense.Stage601.execute M z601
  have through606 := stitch 560 41 5 through601 step601
  obtain ⟨z611, step606⟩ := ReferenceDense.Stage606.execute M z606
  have through611 := stitch 560 46 5 through606 step606
  obtain ⟨z616, step611⟩ := ReferenceDense.Stage611.execute M z611
  have through616 := stitch 560 51 5 through611 step611
  obtain ⟨z621, step616⟩ := ReferenceDense.Stage616.execute M z616
  have through621 := stitch 560 56 5 through616 step616
  have termThrough591 := stitch 580 6 5 step580 step586
  have termThrough596 := stitch 580 11 5 termThrough591 step591
  have termThrough601 := stitch 580 16 5 termThrough596 step596
  have termThrough606 := stitch 580 21 5 termThrough601 step601
  have termThrough611 := stitch 580 26 5 termThrough606 step606
  have termThrough616 := stitch 580 31 5 termThrough611 step611
  have termThrough621 := stitch 580 36 5 termThrough616 step616
  have term := retain termThrough621 word580 (by decide +kernel)
  obtain ⟨z626, step621, word626⟩ := ReferenceDense.Stage621.execute_nan M z621 term
  have through626 := stitch 560 61 5 through621 step621
  obtain ⟨z631, step626, word631⟩ := ReferenceDense.Stage626.execute_nan M z626 word626
  have through631 := stitch 560 66 5 through626 step626
  obtain ⟨z636, step631, word636⟩ := ReferenceDense.Stage631.execute_nan M z631 word631
  have through636 := stitch 560 71 5 through631 step631
  obtain ⟨z644, step636, word644⟩ := ReferenceMatrix.InputFromKey.execute M z636 word636
  have through644 := stitch 560 76 8 through636 step636
  exact ⟨z644, through644, word644⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_dx.KeyNormalizationReplay
