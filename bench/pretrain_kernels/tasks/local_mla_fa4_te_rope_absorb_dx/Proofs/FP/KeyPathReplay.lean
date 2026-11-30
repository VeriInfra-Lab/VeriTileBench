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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.AbsorbedKeyReplay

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


theorem execute (rest : Algebra Word) (s : State Word) (incoming : s.mem "vcat_4" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (slice targetBody 483 92) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, projected, out⟩ := ReferenceMatrix.KeyHead.execute rest s incoming
  obtain ⟨t, grad, word⟩ := input_gradient rest a out
  exact ⟨t, stitch 483 8 84 projected grad, word⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_dx.AbsorbedKeyReplay
