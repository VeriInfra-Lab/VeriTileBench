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

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.KeyRmsReadback

open VeriTile Triton FP.Structural RegisterRenaming
open local_mla_fa4_nonabsorb_varlen_dx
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

private abbrev body := local_mla_fa4_nonabsorb_varlen_dx.Kernels.original.surfaceBody
private abbrev limits := local_mla_fa4_nonabsorb_varlen_dx.BufferBounds.bounds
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

attribute [local irreducible] local_mla_fa4_nonabsorb_varlen_dx.Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word)
    (word : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) limits (slice body 584 84) s t ∧ t.mem "vmm_7" 0 = nan := by
  let a := s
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
  exact ⟨t, pin (rms.concat input) (adjacent body 584 76 8), result⟩
#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.KeyRmsReadback
