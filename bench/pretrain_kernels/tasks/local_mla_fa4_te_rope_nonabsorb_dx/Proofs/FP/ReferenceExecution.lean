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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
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
private abbrev configured (rest : Algebra Word) := withBf16Add (withBf16Negate rest)
private abbrev machine (rest : Algebra Word) := primitive (withKeyWidth (Models.referenceSeed (configured rest)))
abbrev backend (rest : Algebra Word) := Models.referenceBackend (configured rest)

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

attribute [local irreducible] local_mla_fa4_te_rope_nonabsorb_dx.Kernels.original in
private theorem rotate (rest : Algebra Word) (s : State Word) (known : s.mem "vbmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) caps (slice 436 116) s t ∧ t.mem "vcat_6" 0 = nan := by
  let M := machine rest
  obtain ⟨z442, step436⟩ := ReferenceDense.Stage436.execute (Models.referenceDonor (configured rest)) s
  rw [Models.reference_donor (configured rest)] at step436
  obtain ⟨z447, step442⟩ := ReferenceDense.Stage442.execute M z442
  have through447 := stitch 436 6 5 step436 step442
  obtain ⟨z452, step447⟩ := ReferenceDense.Stage447.execute M z447
  have through452 := stitch 436 11 5 through447 step447
  obtain ⟨z457, step452⟩ := ReferenceDense.Stage452.execute M z452
  have through457 := stitch 436 16 5 through452 step452
  obtain ⟨z462, step457⟩ := ReferenceDense.Stage457.execute M z457
  have through462 := stitch 436 21 5 through457 step457
  obtain ⟨z467, step462⟩ := ReferenceDense.Stage462.execute M z462
  have through467 := stitch 436 26 5 through462 step462
  obtain ⟨z472, step467⟩ := ReferenceDense.Stage467.execute M z467
  have through472 := stitch 436 31 5 through467 step467
  obtain ⟨z477, step472⟩ := ReferenceDense.Stage472.execute M z472
  have through477 := stitch 436 36 5 through472 step472
  obtain ⟨z482, step477⟩ := ReferenceDense.Stage477.execute M z477
  have through482 := stitch 436 41 5 through477 step477
  obtain ⟨z487, step482⟩ := ReferenceDense.Stage482.execute M z482
  have through487 := stitch 436 46 5 through482 step482
  obtain ⟨z492, step487⟩ := ReferenceDense.Stage487.execute M z487
  have through492 := stitch 436 51 5 through487 step487
  obtain ⟨z497, step492⟩ := ReferenceDense.Stage492.execute M z492
  have through497 := stitch 436 56 5 through492 step492
  obtain ⟨z502, step497⟩ := ReferenceDense.Stage497.execute M z497
  have through502 := stitch 436 61 5 through497 step497
  obtain ⟨z507, step502⟩ := ReferenceDense.Stage502.execute M z502
  have through507 := stitch 436 66 5 through502 step502
  obtain ⟨z512, step507⟩ := ReferenceDense.Stage507.execute M z507
  have through512 := stitch 436 71 5 through507 step507
  obtain ⟨z517, step512⟩ := ReferenceDense.Stage512.execute M z512
  have through517 := stitch 436 76 5 through512 step512
  obtain ⟨z522, step517⟩ := ReferenceDense.Stage517.execute M z517
  have through522 := stitch 436 81 5 through517 step517
  obtain ⟨z527, step522⟩ := ReferenceDense.Stage522.execute M z522
  have through527 := stitch 436 86 5 through522 step522
  obtain ⟨z532, step527⟩ := ReferenceDense.Stage527.execute M z527
  have through532 := stitch 436 91 5 through527 step527
  obtain ⟨z537, step532⟩ := ReferenceDense.Stage532.execute M z532
  have through537 := stitch 436 96 5 through532 step532
  obtain ⟨z542, step537⟩ := ReferenceDense.Stage537.execute M z537
  have through542 := stitch 436 101 5 through537 step537
  have keyAt542 := retain through542 known (by decide +kernel)
  obtain ⟨z547, step542, word547⟩ := ReferenceDense.Stage542.execute_nan M z542 keyAt542
  have through547 := stitch 436 106 5 through542 step542
  obtain ⟨z552, step547⟩ := ReferenceDense.Stage547.execute M z547
  have through552 := stitch 436 111 5 through547 step547
  exact ⟨z552, through552, retain step547 word547 (by decide +kernel)⟩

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
  let source := Models.referenceDonor (withBf16Negate rest)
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

theorem execute (rest : Algebra Word) (s : State Word) (input : CandidateProjection.Inputs s) :
    ∃ t, Trace (backend rest) caps body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, before, prob⟩ := ReferenceForward.execute (configured rest) s input
  obtain ⟨b, grad, nanGrad⟩ := ReferenceGradient.execute (configured rest) a prob
  obtain ⟨c, qGrad⟩ := ReferenceQueryAdjoint.execute (machine rest) b
  obtain ⟨d, rot, key⟩ := rotate rest c (retain qGrad nanGrad (by decide +kernel))
  obtain ⟨e, keyRun, keyWord⟩ := key_path rest d key
  obtain ⟨f, queryRun⟩ := query_path rest e
  obtain ⟨t, outRun, observed⟩ := write_output rest f (retain queryRun keyWord (by decide +kernel))
  have beforeDot := concatenate_prefix (body := body) (offset := 382) (count := 50) before grad
  have beforeRot := concatenate_prefix (body := body) (offset := 432) (count := 4) beforeDot qGrad
  have afterRot := concatenate_prefix (body := body) (offset := 436) (count := 116) beforeRot rot
  have afterKey := concatenate_prefix (body := body) (offset := 552) (count := 92) afterRot keyRun
  have afterQuery := concatenate_prefix (body := body) (offset := 644) (count := 87) afterKey queryRun
  exact ⟨t, concatenate_tail (body := body) (offset := 731) afterQuery outRun, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_dx.ReferenceExecution
