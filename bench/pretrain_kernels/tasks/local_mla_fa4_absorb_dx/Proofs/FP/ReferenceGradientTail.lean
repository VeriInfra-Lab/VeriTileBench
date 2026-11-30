import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.WitnessBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceSecondDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryMiddle
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.RotaryEnd
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.JoinKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.JoinQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientSum
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyGradientEnd
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.KeyJoin
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceMatrix.QueryHead
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceMatrix.InputFromQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.QueryGradientBegin
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.ReferenceDense.QueryGradientEnd

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceDense.ChangedRotary
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Key1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Key2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Key3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Key4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Query1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Query2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Query3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Query4
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Rotary1
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Rotary2
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Rotary3
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_dx.Proofs.FP.ReferenceTailTransfer.Rotary4

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceGradientTail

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
open ReferenceTailTransfer

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 9100000

private abbrev targetBody := Kernels.original.surfaceBody
private abbrev limits := WitnessBounds.bounds
private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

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

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem first_rotary (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 367 71) s t := by
  obtain ⟨p373, ran367⟩ := ReferenceDense.Stage367.execute rest s
  obtain ⟨p378, ran373⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage373.execute rest p373
  have ran373 := at373 ran373
  have through378 := stitch 367 6 5 ran367 ran373
  obtain ⟨p383, ran378⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage378.execute rest p378
  have ran378 := at378 ran378
  have through383 := stitch 367 11 5 through378 ran378
  obtain ⟨p388, ran383⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage383.execute rest p383
  have ran383 := at383 ran383
  have through388 := stitch 367 16 5 through383 ran383
  obtain ⟨p393, ran388⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage388.execute rest p388
  have ran388 := at388 ran388
  have through393 := stitch 367 21 5 through388 ran388
  obtain ⟨p398, ran393⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage393.execute rest p393
  have ran393 := at393 ran393
  have through398 := stitch 367 26 5 through393 ran393
  obtain ⟨p403, ran398⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage398.execute rest p398
  have ran398 := at398 ran398
  have through403 := stitch 367 31 5 through398 ran398
  obtain ⟨p408, ran403⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage403.execute rest p403
  have ran403 := at403 ran403
  have through408 := stitch 367 36 5 through403 ran403
  obtain ⟨p413, ran408⟩ := ReferenceDense.Stage408.execute rest p408
  have through413 := stitch 367 41 5 through408 ran408
  obtain ⟨p418, ran413⟩ := ReferenceDense.Stage413.execute rest p413
  have through418 := stitch 367 46 5 through413 ran413
  obtain ⟨p423, ran418⟩ := ReferenceDense.Stage418.execute rest p418
  have through423 := stitch 367 51 5 through418 ran418
  obtain ⟨p428, ran423⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage423.execute rest p423
  have ran423 := at423 ran423
  have through428 := stitch 367 56 5 through423 ran423
  obtain ⟨p433, ran428⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage428.execute rest p428
  have ran428 := at428 ran428
  have through433 := stitch 367 61 5 through428 ran428
  obtain ⟨p438, ran433⟩ := ReferenceDense.Stage433.execute rest p433
  have through438 := stitch 367 66 5 through433 ran433
  exact ⟨p438, through438⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem second_rotary (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 438 35) s t := by
  obtain ⟨p443, ran438⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage438.execute rest s
  have ran438 := at438 ran438
  obtain ⟨p448, ran443⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage443.execute rest p443
  have ran443 := at443 ran443
  have through448 := stitch 438 5 5 ran438 ran443
  obtain ⟨p453, ran448⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage448.execute rest p448
  have ran448 := at448 ran448
  have through453 := stitch 438 10 5 through448 ran448
  obtain ⟨p458, ran453⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage453.execute rest p453
  have ran453 := at453 ran453
  have through458 := stitch 438 15 5 through453 ran453
  obtain ⟨p463, ran458⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage458.execute rest p458
  have ran458 := at458 ran458
  have through463 := stitch 438 20 5 through458 ran458
  obtain ⟨p468, ran463⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage463.execute rest p463
  have ran463 := at463 ran463
  have through468 := stitch 438 25 5 through463 ran463
  obtain ⟨p473, ran468⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage468.execute rest p468
  have ran468 := at468 ran468
  have through473 := stitch 438 30 5 through468 ran468
  exact ⟨p473, through473⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem through_correction (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 511 41) s t := by
  obtain ⟨p517, ran511⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage511.execute rest s
  have ran511 := at511 ran511
  obtain ⟨p522, ran517⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage517.execute rest p517
  have ran517 := at517 ran517
  have through522 := stitch 511 6 5 ran511 ran517
  obtain ⟨p527, ran522⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage522.execute rest p522
  have ran522 := at522 ran522
  have through527 := stitch 511 11 5 through522 ran522
  obtain ⟨p532, ran527⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage527.execute rest p527
  have ran527 := at527 ran527
  have through532 := stitch 511 16 5 through527 ran527
  obtain ⟨p537, ran532⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage532.execute rest p532
  have ran532 := at532 ran532
  have through537 := stitch 511 21 5 through532 ran532
  obtain ⟨p542, ran537⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage537.execute rest p537
  have ran537 := at537 ran537
  have through542 := stitch 511 26 5 through537 ran537
  obtain ⟨p547, ran542⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage542.execute rest p542
  have ran542 := at542 ran542
  have through547 := stitch 511 31 5 through542 ran542
  obtain ⟨p552, ran547⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage547.execute rest p547
  have ran547 := at547 ran547
  have through552 := stitch 511 36 5 through547 ran547
  exact ⟨p552, through552⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem query_preparation (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 575 79) s t := by
  obtain ⟨p583, ran575⟩ := ReferenceMatrix.QueryHead.execute rest s
  obtain ⟨p588, ran583⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage583.execute rest p583
  have ran583 := at583 ran583
  have through588 := stitch 575 8 5 ran575 ran583
  obtain ⟨p593, ran588⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage588.execute rest p588
  have ran588 := at588 ran588
  have through593 := stitch 575 13 5 through588 ran588
  obtain ⟨p598, ran593⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage593.execute rest p593
  have ran593 := at593 ran593
  have through598 := stitch 575 18 5 through593 ran593
  obtain ⟨p603, ran598⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage598.execute rest p598
  have ran598 := at598 ran598
  have through603 := stitch 575 23 5 through598 ran598
  obtain ⟨p609, ran603⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage603.execute rest p603
  have ran603 := at603 ran603
  have through609 := stitch 575 28 6 through603 ran603
  obtain ⟨p614, ran609⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage609.execute rest p609
  have ran609 := at609 ran609
  have through614 := stitch 575 34 5 through609 ran609
  obtain ⟨p619, ran614⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage614.execute rest p614
  have ran614 := at614 ran614
  have through619 := stitch 575 39 5 through614 ran614
  obtain ⟨p624, ran619⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage619.execute rest p619
  have ran619 := at619 ran619
  have through624 := stitch 575 44 5 through619 ran619
  obtain ⟨p629, ran624⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage624.execute rest p624
  have ran624 := at624 ran624
  have through629 := stitch 575 49 5 through624 ran624
  obtain ⟨p634, ran629⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage629.execute rest p629
  have ran629 := at629 ran629
  have through634 := stitch 575 54 5 through629 ran629
  obtain ⟨p639, ran634⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage634.execute rest p634
  have ran634 := at634 ran634
  have through639 := stitch 575 59 5 through634 ran634
  obtain ⟨p644, ran639⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage639.execute rest p639
  have ran639 := at639 ran639
  have through644 := stitch 575 64 5 through639 ran639
  obtain ⟨p649, ran644⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage644.execute rest p644
  have ran644 := at644 ran644
  have through649 := stitch 575 69 5 through644 ran644
  obtain ⟨p654, ran649⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage649.execute rest p649
  have ran649 := at649 ran649
  have through654 := stitch 575 74 5 through649 ran649
  exact ⟨p654, through654⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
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

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
private theorem input_gradient (rest : Algebra Word) (s : State Word) (arrived : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 491 84) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, widened, aw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage491.execute_nan rest s arrived
  have widened := at491 widened
  obtain ⟨b, weighted, bw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage496.execute_nan rest a aw
  have weighted := at496 weighted
  obtain ⟨c, rowSquares⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage501.execute rest b
  have rowSquares := at501 rowSquares
  obtain ⟨d, direct, dw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage506.execute_nan rest c (preserve rowSquares bw (by decide +kernel))
  have direct := at506 direct
  obtain ⟨e, correction⟩ := through_correction rest d
  obtain ⟨f, merged, fw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage552.execute_nan rest e (preserve correction dw (by decide +kernel))
  have merged := at552 merged
  obtain ⟨g, narrowed, gw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage557.execute_nan rest f fw
  have narrowed := at557 narrowed
  obtain ⟨h, joined, hw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceDense.Stage562.execute_nan rest g gw
  have joined := at562 joined
  obtain ⟨t, projected, tw⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromKey.execute rest h hw
  have projected := at567 projected
  have first := stitch 491 15 5 (stitch 491 10 5 (stitch 491 5 5 widened weighted) rowSquares) direct
  have second := stitch 491 71 5
    (stitch 491 66 5 (stitch 491 61 5 (stitch 491 20 41 first correction) merged) narrowed) joined
  exact ⟨t, stitch 491 76 8 second projected, tw⟩

attribute [local irreducible] local_mla_fa4_absorb_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (arrived : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 363 299) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, first, known⟩ := head_gradient rest s arrived
  obtain ⟨b, second, result⟩ := input_gradient rest a known
  obtain ⟨d, prefixRun⟩ := query_preparation rest b
  obtain ⟨t, projected⟩ := local_mla_fa4_hd256_absorb_dx.ReferenceMatrix.InputFromQuery.execute rest d
  have projected := at654 projected
  have queryRun := stitch 575 79 8 prefixRun projected
  exact ⟨t, stitch 363 212 87 (stitch 363 128 84 first second) queryRun,
    preserve queryRun result (by decide +kernel)⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.ReferenceGradientTail
