import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceFirstDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceSecondDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryEnd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.JoinKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.JoinQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientSum
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientEnd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.InputFromQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.QueryGradientBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.QueryGradientEnd

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceGradientTail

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
private theorem first_rotary (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 367 71) s t := by
  obtain ⟨p373, ran367⟩ := ReferenceDense.Stage367.execute rest s
  obtain ⟨p378, ran373⟩ := ReferenceDense.Stage373.execute rest p373
  have through378 := stitch 367 6 5 ran367 ran373
  obtain ⟨p383, ran378⟩ := ReferenceDense.Stage378.execute rest p378
  have through383 := stitch 367 11 5 through378 ran378
  obtain ⟨p388, ran383⟩ := ReferenceDense.Stage383.execute rest p383
  have through388 := stitch 367 16 5 through383 ran383
  obtain ⟨p393, ran388⟩ := ReferenceDense.Stage388.execute rest p388
  have through393 := stitch 367 21 5 through388 ran388
  obtain ⟨p398, ran393⟩ := ReferenceDense.Stage393.execute rest p393
  have through398 := stitch 367 26 5 through393 ran393
  obtain ⟨p403, ran398⟩ := ReferenceDense.Stage398.execute rest p398
  have through403 := stitch 367 31 5 through398 ran398
  obtain ⟨p408, ran403⟩ := ReferenceDense.Stage403.execute rest p403
  have through408 := stitch 367 36 5 through403 ran403
  obtain ⟨p413, ran408⟩ := ReferenceDense.Stage408.execute rest p408
  have through413 := stitch 367 41 5 through408 ran408
  obtain ⟨p418, ran413⟩ := ReferenceDense.Stage413.execute rest p413
  have through418 := stitch 367 46 5 through413 ran413
  obtain ⟨p423, ran418⟩ := ReferenceDense.Stage418.execute rest p418
  have through423 := stitch 367 51 5 through418 ran418
  obtain ⟨p428, ran423⟩ := ReferenceDense.Stage423.execute rest p423
  have through428 := stitch 367 56 5 through423 ran423
  obtain ⟨p433, ran428⟩ := ReferenceDense.Stage428.execute rest p428
  have through433 := stitch 367 61 5 through428 ran428
  obtain ⟨p438, ran433⟩ := ReferenceDense.Stage433.execute rest p433
  have through438 := stitch 367 66 5 through433 ran433
  exact ⟨p438, through438⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
private theorem second_rotary (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 438 35) s t := by
  obtain ⟨p443, ran438⟩ := ReferenceDense.Stage438.execute rest s
  obtain ⟨p448, ran443⟩ := ReferenceDense.Stage443.execute rest p443
  have through448 := stitch 438 5 5 ran438 ran443
  obtain ⟨p453, ran448⟩ := ReferenceDense.Stage448.execute rest p448
  have through453 := stitch 438 10 5 through448 ran448
  obtain ⟨p458, ran453⟩ := ReferenceDense.Stage453.execute rest p453
  have through458 := stitch 438 15 5 through453 ran453
  obtain ⟨p463, ran458⟩ := ReferenceDense.Stage458.execute rest p458
  have through463 := stitch 438 20 5 through458 ran458
  obtain ⟨p468, ran463⟩ := ReferenceDense.Stage463.execute rest p463
  have through468 := stitch 438 25 5 through463 ran463
  obtain ⟨p473, ran468⟩ := ReferenceDense.Stage468.execute rest p468
  have through473 := stitch 438 30 5 through468 ran468
  exact ⟨p473, through473⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
private theorem through_correction (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 511 41) s t := by
  obtain ⟨p517, ran511⟩ := ReferenceDense.Stage511.execute rest s
  obtain ⟨p522, ran517⟩ := ReferenceDense.Stage517.execute rest p517
  have through522 := stitch 511 6 5 ran511 ran517
  obtain ⟨p527, ran522⟩ := ReferenceDense.Stage522.execute rest p522
  have through527 := stitch 511 11 5 through522 ran522
  obtain ⟨p532, ran527⟩ := ReferenceDense.Stage527.execute rest p527
  have through532 := stitch 511 16 5 through527 ran527
  obtain ⟨p537, ran532⟩ := ReferenceDense.Stage532.execute rest p532
  have through537 := stitch 511 21 5 through532 ran532
  obtain ⟨p542, ran537⟩ := ReferenceDense.Stage537.execute rest p537
  have through542 := stitch 511 26 5 through537 ran537
  obtain ⟨p547, ran542⟩ := ReferenceDense.Stage542.execute rest p542
  have through547 := stitch 511 31 5 through542 ran542
  obtain ⟨p552, ran547⟩ := ReferenceDense.Stage547.execute rest p547
  have through552 := stitch 511 36 5 through547 ran547
  exact ⟨p552, through552⟩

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

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
private theorem head_gradient (rest : Algebra Word) (s : State Word) (arrived : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 363 128) s t ∧ t.mem "vmm_6" 0 = nan := by
  obtain ⟨a, secondDot⟩ := ReferenceSecondDot.execute (machine rest) s
  obtain ⟨b, rotaryA⟩ := first_rotary rest a
  obtain ⟨c, rotaryB⟩ := second_rotary rest b
  have first : Trace (arithmetic rest) limits (slice targetBody 363 4) s a := secondDot
  have toC := stitch 363 75 35 (stitch 363 4 71 first rotaryA) rotaryB
  obtain ⟨d, joinKey, known⟩ := ReferenceDense.Stage473.execute_nan rest c (preserve toC arrived (by decide +kernel))
  obtain ⟨e, joinQuery⟩ := ReferenceDense.Stage478.execute rest d
  obtain ⟨t, projected, out⟩ := ReferenceMatrix.KeyHead.execute rest e (preserve joinQuery known (by decide +kernel))
  exact ⟨t, stitch 363 120 8 (stitch 363 115 5 (stitch 363 110 5 toC joinKey) joinQuery) projected, out⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
private theorem input_gradient (rest : Algebra Word) (s : State Word) (arrived : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 491 84) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, widened, aw⟩ := ReferenceDense.Stage491.execute_nan rest s arrived
  obtain ⟨b, weighted, bw⟩ := ReferenceDense.Stage496.execute_nan rest a aw
  obtain ⟨c, rowSquares⟩ := ReferenceDense.Stage501.execute rest b
  obtain ⟨d, direct, dw⟩ := ReferenceDense.Stage506.execute_nan rest c (preserve rowSquares bw (by decide +kernel))
  obtain ⟨e, correction⟩ := through_correction rest d
  obtain ⟨f, merged, fw⟩ := ReferenceDense.Stage552.execute_nan rest e (preserve correction dw (by decide +kernel))
  obtain ⟨g, narrowed, gw⟩ := ReferenceDense.Stage557.execute_nan rest f fw
  obtain ⟨h, joined, hw⟩ := ReferenceDense.Stage562.execute_nan rest g gw
  obtain ⟨t, projected, tw⟩ := ReferenceMatrix.InputFromKey.execute rest h hw
  have first := stitch 491 15 5 (stitch 491 10 5 (stitch 491 5 5 widened weighted) rowSquares) direct
  have second := stitch 491 71 5
    (stitch 491 66 5 (stitch 491 61 5 (stitch 491 20 41 first correction) merged) narrowed) joined
  exact ⟨t, stitch 491 76 8 second projected, tw⟩

attribute [local irreducible] local_mla_fa4_hd256_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (arrived : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 363 299) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, first, known⟩ := head_gradient rest s arrived
  obtain ⟨b, second, result⟩ := input_gradient rest a known
  obtain ⟨d, prefixRun⟩ := query_preparation rest b
  obtain ⟨t, projected⟩ := ReferenceMatrix.InputFromQuery.execute rest d
  have queryRun := stitch 575 79 8 prefixRun projected
  exact ⟨t, stitch 363 212 87 (stitch 363 128 84 first second) queryRun,
    preserve queryRun result (by decide +kernel)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.ReferenceGradientTail
