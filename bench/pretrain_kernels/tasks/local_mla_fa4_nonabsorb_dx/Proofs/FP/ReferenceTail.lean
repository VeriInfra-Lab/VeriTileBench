import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_dx.Proofs.FP.ReferenceSum
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceForward
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceGradient
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceQueryAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceWriteSource.Slice
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.OutputStore
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.WitnessFrames
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.RotaryKey
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.RotaryQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.JoinAdjoints
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.KeyNormPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.KeyNormScale
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.KeyNormJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.QueryNormPrelude
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.QueryNormScale
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceDense.QueryNormJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceMatrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_dx.Proofs.FP.ReferenceMatrix.InputFromQuery

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceTail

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
private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate (VeriTile.Triton.FP.FA4Shape.withBf16Sums rest))
private abbrev machine (rest : Algebra Word) := primitive (withKeyWidth (Models.referenceSeed (configured rest)))
abbrev backend (rest : Algebra Word) := Models.referenceBackend (configured rest)

abbrev arithmeticState (rest : Algebra Word) := machine rest

abbrev prefixModel (rest : Algebra Word) :=
  Models.angles (withKeyWidth (Models.referenceSeed (configured rest)))

abbrev derivativeModel (rest : Algebra Word) := Models.referenceDonor (configured rest)

theorem derivative_backend (rest : Algebra Word) :
    local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities.arithmetic (derivativeModel rest) =
      backend rest :=
  Models.reference_donor (configured rest)

theorem sum_supported (rest : Algebra Word) :
    ReferenceSum.Supports (VeriTile.Triton.FP.NonAbsorbWideScore.model (arithmeticState rest)) := by
  unfold ReferenceSum.Supports
  intro p shape ax keep xs
  rfl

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


theorem join_adjoint (rest : Algebra Word) (s : State Word) (known : s.mem "vbmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps (slice 507 45) s t ∧ t.mem "vcat_6" 0 = nan := by
  let M := machine rest
  obtain ⟨a, ra⟩ := ReferenceDense.Stage507.execute M s
  obtain ⟨b, rb⟩ := ReferenceDense.Stage512.execute M a
  obtain ⟨c, rc⟩ := ReferenceDense.Stage517.execute M b
  obtain ⟨d, rd⟩ := ReferenceDense.Stage522.execute M c
  obtain ⟨e, re⟩ := ReferenceDense.Stage527.execute M d
  obtain ⟨f, rf⟩ := ReferenceDense.Stage532.execute M e
  obtain ⟨g, rg⟩ := ReferenceDense.Stage537.execute M f
  have before := stitch 507 30 5
    (stitch 507 25 5 (stitch 507 20 5 (stitch 507 15 5
      (stitch 507 10 5 (stitch 507 5 5 ra rb) rc) rd) re) rf) rg
  have key := retain before known (by decide +kernel)
  obtain ⟨h, rh, word⟩ := ReferenceDense.Stage542.execute_nan M g key
  obtain ⟨t, rt⟩ := ReferenceDense.Stage547.execute M h
  exact ⟨t, stitch 507 40 5 (stitch 507 35 5 before rh) rt,
    retain rt word (by decide +kernel)⟩

#axiomsClean join_adjoint

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original in
private theorem key_path (rest : Algebra Word) (s : State Word) (known : s.mem "vcat_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps (slice 552 92) s t ∧ t.mem "vmm_7" 0 = nan := by
  let M := machine rest
  obtain ⟨z560, step552, word560⟩ := ReferenceMatrix.KeyHead.execute M s known
  obtain ⟨z565, step560, word565⟩ := ReferenceDense.Stage560.execute_nan M z560 word560
  have through565 := stitch 552 8 5 step552 step560
  obtain ⟨z570, step565, word570⟩ := ReferenceDense.Stage565.execute_nan M z565 word565
  have through570 := stitch 552 13 5 through565 step565
  obtain ⟨z575, step570⟩ := ReferenceDense.Stage570.execute M z570
  have through575 := stitch 552 18 5 through570 step570
  have latent := retain step570 word570 (by decide +kernel)
  obtain ⟨z580, step575, word580⟩ := ReferenceDense.Stage575.execute_nan M z575 latent
  have through580 := stitch 552 23 5 through575 step575
  obtain ⟨z586, step580⟩ := ReferenceDense.Stage580.execute M z580
  have through586 := stitch 552 28 6 through580 step580
  obtain ⟨z591, step586⟩ := ReferenceDense.Stage586.execute M z586
  have through591 := stitch 552 34 5 through586 step586
  obtain ⟨z596, step591⟩ := ReferenceDense.Stage591.execute M z591
  have through596 := stitch 552 39 5 through591 step591
  obtain ⟨z601, step596⟩ := ReferenceDense.Stage596.execute M z596
  have through601 := stitch 552 44 5 through596 step596
  obtain ⟨z606, step601⟩ := ReferenceDense.Stage601.execute M z601
  have through606 := stitch 552 49 5 through601 step601
  obtain ⟨z611, step606⟩ := ReferenceDense.Stage606.execute M z606
  have through611 := stitch 552 54 5 through606 step606
  obtain ⟨z616, step611⟩ := ReferenceDense.Stage611.execute M z611
  have through616 := stitch 552 59 5 through611 step611
  obtain ⟨z621, step616⟩ := ReferenceDense.Stage616.execute M z616
  have through621 := stitch 552 64 5 through616 step616
  have termThrough591 := stitch 580 6 5 step580 step586
  have termThrough596 := stitch 580 11 5 termThrough591 step591
  have termThrough601 := stitch 580 16 5 termThrough596 step596
  have termThrough606 := stitch 580 21 5 termThrough601 step601
  have termThrough611 := stitch 580 26 5 termThrough606 step606
  have termThrough616 := stitch 580 31 5 termThrough611 step611
  have termThrough621 := stitch 580 36 5 termThrough616 step616
  have term := retain termThrough621 word580 (by decide +kernel)
  obtain ⟨z626, step621, word626⟩ := ReferenceDense.Stage621.execute_nan M z621 term
  have through626 := stitch 552 69 5 through621 step621
  obtain ⟨z631, step626, word631⟩ := ReferenceDense.Stage626.execute_nan M z626 word626
  have through631 := stitch 552 74 5 through626 step626
  obtain ⟨z636, step631, word636⟩ := ReferenceDense.Stage631.execute_nan M z631 word631
  have through636 := stitch 552 79 5 through631 step631
  obtain ⟨z644, step636, word644⟩ := ReferenceMatrix.InputFromKey.execute M z636 word636
  have through644 := stitch 552 84 8 through636 step636
  exact ⟨z644, through644, word644⟩

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original in
private theorem query_path (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) caps (slice 644 87) s t := by
  let M := machine rest
  obtain ⟨z652, step644⟩ := ReferenceMatrix.QueryHead.execute M s
  obtain ⟨z657, step652⟩ := ReferenceDense.Stage652.execute M z652
  have through657 := stitch 644 8 5 step644 step652
  obtain ⟨z662, step657⟩ := ReferenceDense.Stage657.execute M z657
  have through662 := stitch 644 13 5 through657 step657
  obtain ⟨z667, step662⟩ := ReferenceDense.Stage662.execute M z662
  have through667 := stitch 644 18 5 through662 step662
  obtain ⟨z672, step667⟩ := ReferenceDense.Stage667.execute M z667
  have through672 := stitch 644 23 5 through667 step667
  obtain ⟨z678, step672⟩ := ReferenceDense.Stage672.execute M z672
  have through678 := stitch 644 28 6 through672 step672
  obtain ⟨z683, step678⟩ := ReferenceDense.Stage678.execute M z678
  have through683 := stitch 644 34 5 through678 step678
  obtain ⟨z688, step683⟩ := ReferenceDense.Stage683.execute M z683
  have through688 := stitch 644 39 5 through683 step683
  obtain ⟨z693, step688⟩ := ReferenceDense.Stage688.execute M z688
  have through693 := stitch 644 44 5 through688 step688
  obtain ⟨z698, step693⟩ := ReferenceDense.Stage693.execute M z693
  have through698 := stitch 644 49 5 through693 step693
  obtain ⟨z703, step698⟩ := ReferenceDense.Stage698.execute M z698
  have through703 := stitch 644 54 5 through698 step698
  obtain ⟨z708, step703⟩ := ReferenceDense.Stage703.execute M z703
  have through708 := stitch 644 59 5 through703 step703
  obtain ⟨z713, step708⟩ := ReferenceDense.Stage708.execute M z708
  have through713 := stitch 644 64 5 through708 step708
  obtain ⟨z718, step713⟩ := ReferenceDense.Stage713.execute M z713
  have through718 := stitch 644 69 5 through713 step713
  obtain ⟨z723, step718⟩ := ReferenceDense.Stage718.execute M z718
  have through723 := stitch 644 74 5 through718 step718
  obtain ⟨z731, step723⟩ := ReferenceMatrix.InputFromQuery.execute M z723
  have through731 := stitch 644 79 8 through723 step723
  exact ⟨z731, through731⟩


attribute [local irreducible] relabel in
private theorem write_output (rest : Algebra Word) (s : State Word)
    (data : s.mem "vmm_7" 0 = nan) :
    ∃ t, Trace (backend rest) caps (body.drop 731) s t ∧ t.mem "out" 0 = nan := by
  let source := Models.referenceDonor (withBf16Negate (VeriTile.Triton.FP.FA4Shape.withBf16Sums rest))
  let names := ReferenceWriteSource.names
  have same : names.symm.regions "vmm_7" = "vmm_7" := by decide +kernel
  have left : (relabel names.symm s).mem "vmm_7" 0 = nan :=
    (same ▸ relabel_mem names.symm s "vmm_7" 0).trans data
  obtain ⟨t, trace, out⟩ := local_mla_fa4_hd256_absorb_dx.OutputStore.original source (relabel names.symm s) left
  have pushed : withBf16Add source = Models.referenceDonor (configured rest) := by
    simp only [source, Models.referenceDonor, Models.angles, configured, withBf16Add,
      local_mla_fa4_te_rope_absorb_fwd.AngleWords.profile,
      local_mla_fa4_te_rope_absorb_fwd.AngleWords.with_origin,
      local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.withSincos]
    congr 1
    funext p d op a b
    cases d <;> cases op <;> rfl
  rw [pushed, Models.reference_donor (configured rest)] at trace
  have moved := ReferenceWriteSource.Slice.execute (backend rest) s t trace
  have last : slice 731 9 = body.drop 731 := rfl
  exact ⟨relabel names t, pin moved last, (relabel_mem names t "out" 0).trans out⟩

theorem execute (rest : Algebra Word) (s : State Word) (atKey : s.mem "vcat_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps (slice 552 188) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, key, word⟩ := key_path rest s atKey
  obtain ⟨b, query⟩ := query_path rest a
  obtain ⟨t, finish, output⟩ := write_output rest b (retain query word (by decide +kernel))
  have suffix : body.drop 731 = slice 731 9 := rfl
  exact ⟨t, stitch 552 179 9 (stitch 552 92 87 key query) (pin finish suffix), output⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_dx.ReferenceTail
