import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSafety
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.HeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.WidenKeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.WeightGain
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.ScaleKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.AddCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.NarrowKey
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.LatentPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.SumInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.StoreOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceTailTrace

open VeriTile Triton FP.Structural
open local_mla_fa4_absorb_varlen_dx
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 17500000

private abbrev body := local_mla_fa4_absorb_varlen_dx.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev nan16 := FP.Value.qNaN .bf16
private abbrev slice (start width : Nat) := (body.drop start).take width

private theorem split_at {M : Algebra Word} {s t : State Word} (start count rest : Nat)
    (ran : Trace M limits (slice start (count + rest)) s t) :
    ∃ q, Trace M limits (slice start count) s q ∧ Trace M limits (slice (start + count) rest) q t := by
  have layout : slice start (count + rest) = slice start count ++ slice (start + count) rest := by
    simp only [slice, List.take_add, List.drop_drop, Nat.add_comm start count]
  exact split (pin ran layout)

private theorem carry {M : Algebra Word} {s t : State Word} {code : List ComputeStmt} {r : RegionName}
    {w : Cell Word} (ran : Trace M limits code s t) (word : s.mem r 0 = w)
    (frame : code.all (avoids r) = Bool.true) : t.mem r 0 = w :=
  (preserved M r 0 code frame s t ran.ran).trans word

private theorem same_exit {M : Algebra Word} {s t u : State Word} {code : List ComputeStmt}
    (left : Trace M limits code s t) (right : Trace M limits code s u) : t = u :=
  Option.some.inj (left.ran.symm.trans right.ran)

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.original in
private theorem head_gradient (rest : Algebra Word) (s t : State Word)
    (ran : Trace (backend rest) limits (slice 566 18) s t)
    (initial : s.mem "vbmm_4" 0 = bf nan16) : t.mem "vmm_6" 0 = bf nan16 := by
  obtain ⟨a, concatenate, further⟩ := split_at 566 5 13 ran
  have packed := ReferenceDense.HeadPack.observe rest s a concatenate.ran initial
  obtain ⟨b, query, matmul⟩ := split_at 571 5 8 further
  obtain ⟨q, kernel, word⟩ := ReferenceMatrix.KeyHead.execute rest b (carry query packed (by decide +kernel))
  exact same_exit kernel matmul ▸ word

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.original in
private theorem input_gradient (rest : Algebra Word) (s t : State Word)
    (ran : Trace (backend rest) limits (slice 584 84) s t)
    (initial : s.mem "vmm_6" 0 = bf nan16) : t.mem "vmm_7" 0 = bf nan16 := by
  obtain ⟨a, widen, tail⟩ := split_at 584 5 79 ran
  have w0 := ReferenceDense.WidenKeyHead.observe rest s a widen.ran initial
  obtain ⟨b, weighted, tail⟩ := split_at 589 5 74 tail
  have w1 := ReferenceDense.WeightGain.observe rest a b weighted.ran w0
  obtain ⟨c, square, tail⟩ := split_at 594 5 69 tail
  obtain ⟨d, scale, tail⟩ := split_at 599 5 64 tail
  have w2 := ReferenceDense.ScaleKey.observe rest c d scale.ran (carry square w1 (by decide +kernel))
  obtain ⟨e, correction, tail⟩ := split_at 604 41 23 tail
  obtain ⟨f, merged, tail⟩ := split_at 645 5 18 tail
  have w3 := ReferenceDense.AddCorrection.observe rest e f merged.ran (carry correction w2 (by decide +kernel))
  obtain ⟨g, narrowed, tail⟩ := split_at 650 5 13 tail
  have w4 := ReferenceDense.NarrowKey.observe rest f g narrowed.ran w3
  obtain ⟨h, joined, matmul⟩ := split_at 655 5 8 tail
  have w5 := ReferenceDense.LatentPack.observe rest g h joined.ran w4
  obtain ⟨u, projected, word⟩ := ReferenceMatrix.InputFromKey.execute rest h w5
  exact same_exit projected matmul ▸ word

private theorem adjoint_layout :
    slice 411 21 ++ (slice 432 15 ++ (slice 447 5 ++ slice 452 4)) = slice 411 45 := rfl

private theorem layout :
    slice 411 45 ++ (slice 456 4 ++ (slice 460 106 ++ (slice 566 18 ++
      (slice 584 84 ++ (slice 668 87 ++ slice 755 9))))) = slice 411 353 := rfl

attribute [local irreducible] local_mla_fa4_absorb_varlen_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (scores : s.mem "vsoftmax" 0 = fp nan32)
    (sums : ReferenceTailDense.HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) limits (slice 411 353) s t ∧ t.mem "out" 0 = bf nan16 := by
  obtain ⟨v, bridge, wide⟩ := ReferenceBackwardBridge.execute rest s scores
  obtain ⟨w, softmax, derivatives⟩ := ReferenceSoftmaxAdjoint.execute rest v wide
  obtain ⟨x, scale, weighted⟩ := ReferenceTailScale.execute rest w derivatives
  obtain ⟨a, heads, word⟩ := ReferenceHeadDot.execute (primitive rest) x weighted
  have prelude := pin (bridge.concat (softmax.concat (scale.concat heads))) adjoint_layout
  obtain ⟨b, headDot⟩ := ReferenceFinishSafety.secondHead rest a
  obtain ⟨c, rotary⟩ := ReferenceFinishSafety.rotaryAdjoints rest b sums
  obtain ⟨d, packed⟩ := ReferenceFinishSafety.joinHead rest c
  have head := head_gradient rest c d packed (carry (headDot.concat rotary) word (by decide +kernel))
  obtain ⟨e, key⟩ := ReferenceFinishSafety.keyGradient rest d
  have keyWord := input_gradient rest d e key head
  obtain ⟨f, query⟩ := ReferenceFinishSafety.queryGradient rest e
  obtain ⟨t, final⟩ := ReferenceFinishSafety.writeback rest f
  obtain ⟨u, sum, store⟩ := split_at 755 5 4 final
  have joined := ReferenceDense.SumInputs.observe rest f u sum.ran (carry query keyWord (by decide +kernel))
  have observed := ReferenceDense.StoreOutput.observe rest u t store.ran joined
  exact ⟨t, pin (prelude.concat (headDot.concat (rotary.concat (packed.concat
    (key.concat (query.concat final)))))) layout, observed⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_dx.ReferenceTailTrace
