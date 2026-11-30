import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferencePrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRotarySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceRms
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceQuerySource.Execute
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceMatrix.KeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceMatrix.InputFromKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.WidenKeyHead
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.WeightGain
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.ScaleKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.AddCorrection
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.NarrowKey
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_varlen_dx.Proofs.FP.ReferenceDense.LatentPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceFinishSafety
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.HeadPack
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.SumInputs
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.ReferenceDense.StoreOutput

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceExecution

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_nonabsorb_fwd.ProjectionRun (Inputs)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_varlen_dx.ReferenceTailDense (HasBf16Sums)
open local_mla_fa4_nonabsorb_sink_fwd.WitnessFrames (concatenate_prefix concatenate_tail)
open local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceInitial (split)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 23000000

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := BufferBounds.bounds
private abbrev prior := local_mla_fa4_absorb_varlen_dx.Kernels.original.surfaceBody
private abbrev priorBounds := local_mla_fa4_absorb_varlen_dx.BufferBounds.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)
private abbrev slice (program : List ComputeStmt) (offset count : Nat) := (program.drop offset).take count

private theorem adjacent (program : List ComputeStmt) (offset count extra : Nat) :
    slice program offset count ++ slice program (offset + count) extra =
      slice program offset (count + extra) := by
  simp only [slice, ← List.drop_drop, ← List.take_add]

private theorem divide {M : Algebra Word} {bounds : RegionName → Nat} {s t : State Word}
    (program : List ComputeStmt) (offset count extra : Nat)
    (ran : Trace M bounds (slice program offset (count + extra)) s t) :
    ∃ q, Trace M bounds (slice program offset count) s q ∧
      Trace M bounds (slice program (offset + count) extra) q t :=
  split (pin ran (adjacent program offset count extra).symm)

private theorem carry {M : Algebra Word} {bounds : RegionName → Nat} {s t : State Word}
    {code : List ComputeStmt} {region : RegionName} {word : Cell Word}
    (ran : Trace M bounds code s t) (old : s.mem region 0 = word)
    (unchanged : code.all (avoids region) = Bool.true) : t.mem region 0 = word :=
  (preserved M region 0 code unchanged s t ran.ran).trans old

attribute [local irreducible] Kernels.original relabel in
private theorem rotate (rest : Algebra Word) (s : State Word)
    (sums : HasBf16Sums (arithmetic (primitive rest))) (adjoint : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) limits (slice body 456 120) s t ∧ t.mem "vcat_8" 0 = nan := by
  let n := ReferenceRotarySource.names
  let start := relabel n.symm s
  have orig := relabel_mem n.symm s "vbmm_4" 0
  rw [show n.symm.regions "vbmm_4" = "vbmm_4" by decide +kernel] at orig
  obtain ⟨a, second⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.secondHead rest start
  obtain ⟨b, rotation⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.rotaryAdjoints rest a sums
  obtain ⟨d, combined⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.joinHead rest b
  obtain ⟨c, packing, _⟩ := divide prior 566 10 8 combined
  obtain ⟨e, key, query⟩ := divide prior 566 5 5 packing
  have word := local_mla_fa4_absorb_varlen_dx.ReferenceDense.HeadPack.observe rest b e key.ran
    (carry (second.concat rotation) (orig.trans adjoint) (by decide +kernel))
  have packed := carry query word (by decide +kernel)
  have bound : Trace (backend rest) priorBounds (slice prior 456 120) start c :=
    pin (second.concat (pin (rotation.concat packing) (adjacent prior 460 106 10))) (adjacent prior 456 4 116)
  have observed := relabel_mem n c "vcat_8" 0
  rw [show n.regions "vcat_8" = "vcat_8" by decide +kernel] at observed
  exact ⟨relabel n c, ReferenceRotarySource.execute (backend rest) s c bound, observed.trans packed⟩

attribute [local irreducible] Kernels.original in
private theorem key_gradient (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vcat_8" 0 = nan) :
    ∃ t, Trace (backend rest) limits (slice body 576 92) s t ∧ t.mem "vmm_7" 0 = nan := by
  obtain ⟨a, project, word⟩ := ReferenceMatrix.KeyHead.execute rest s incoming
  obtain ⟨b, rms⟩ := ReferenceRms.execute rest a
  obtain ⟨c, widen, later⟩ := divide body 584 5 71 rms
  have w0 := ReferenceDense.WidenKeyHead.observe rest a c widen.ran word
  obtain ⟨d, weighted, later⟩ := divide body 589 5 66 later
  have w1 := ReferenceDense.WeightGain.observe rest c d weighted.ran w0
  obtain ⟨e, square, later⟩ := divide body 594 5 61 later
  obtain ⟨f, scale, later⟩ := divide body 599 5 56 later
  have w2 := ReferenceDense.ScaleKey.observe rest e f scale.ran (carry square w1 (by decide +kernel))
  obtain ⟨g, correction, later⟩ := divide body 604 41 15 later
  obtain ⟨h, merged, later⟩ := divide body 645 5 10 later
  have w3 := ReferenceDense.AddCorrection.observe rest g h merged.ran (carry correction w2 (by decide +kernel))
  obtain ⟨i, narrowed, joined⟩ := divide body 650 5 5 later
  have w4 := ReferenceDense.NarrowKey.observe rest h i narrowed.ran w3
  have w5 := ReferenceDense.LatentPack.observe rest i b joined.ran w4
  obtain ⟨t, input, result⟩ := ReferenceMatrix.InputFromKey.execute rest b w5
  exact ⟨t, pin (project.concat (pin (rms.concat input) (adjacent body 584 76 8)))
    (adjacent body 576 8 84), result⟩

attribute [local irreducible] Kernels.original relabel in
private theorem finish (rest : Algebra Word) (s : State Word)
    (incoming : s.mem "vmm_7" 0 = nan) :
    ∃ t, Trace (backend rest) limits (slice body 668 96) s t ∧ t.mem "out" 0 = nan := by
  let n := ReferenceQuerySource.names
  let start := relabel n.symm s
  have orig := relabel_mem n.symm s "vmm_7" 0
  rw [show n.symm.regions "vmm_7" = "vmm_7" by decide +kernel] at orig
  obtain ⟨a, query⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.queryGradient rest start
  obtain ⟨t, final⟩ := local_mla_fa4_absorb_varlen_dx.ReferenceFinishSafety.writeback rest a
  obtain ⟨b, sum, store⟩ := divide prior 755 5 4 final
  have joined := local_mla_fa4_absorb_varlen_dx.ReferenceDense.SumInputs.observe rest a b sum.ran
    (carry query (orig.trans incoming) (by decide +kernel))
  have observed := local_mla_fa4_absorb_varlen_dx.ReferenceDense.StoreOutput.observe rest b t store.ran joined
  have atOutput := relabel_mem n t "out" 0
  rw [show n.regions "out" = "out" by decide +kernel] at atOutput
  exact ⟨relabel n t, ReferenceQuerySource.execute (backend rest) s t
    (pin (query.concat final) (adjacent prior 668 87 9)), atOutput.trans observed⟩

private theorem backward_layout :
    slice body 456 120 ++ (slice body 576 92 ++ slice body 668 96) = body.drop 456 := rfl

attribute [local irreducible] Kernels.original in
theorem after_adjoint (rest : Algebra Word) (s : State Word)
    (sums : HasBf16Sums (arithmetic (primitive rest))) (prob : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (backend rest) limits (body.drop 456) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨b, rotation, head⟩ := rotate rest s sums prob
  obtain ⟨c, key, input⟩ := key_gradient rest b head
  obtain ⟨t, last, observed⟩ := finish rest c input
  exact ⟨t, pin (rotation.concat (key.concat last)) backward_layout, observed⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (data : Inputs s)
    (sums : HasBf16Sums (arithmetic (primitive rest))) :
    ∃ t, Trace (backend rest) limits body s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨a, opening, prob⟩ := ReferencePrefix.execute rest s data
  obtain ⟨t, trace, word⟩ := after_adjoint rest a sums prob
  exact ⟨t, concatenate_tail (body := body) (offset := 456) opening trace, word⟩

#axiomsClean after_adjoint
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_varlen_dx.ReferenceExecution
