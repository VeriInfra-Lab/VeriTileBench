import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.NaNDot
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.CandidateMatrix.InputFromKeyTrace
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.GradientModel
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ZeroDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources

import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_vs_nonabsorb_dx.Proofs.FP.SparseCandidateLatentDot

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyInputDot

open VeriTile Triton FP.Structural
open local_mla_fa4_hd256_absorb_dx
open local_mla_fa4_hd256_absorb_dx.CandidateMatrix.InputFromKey
open VeriTile.Triton.FP.NonAbsorbWideScore (nan16)
open VeriTile.Triton.FP.FA4MLA (nan32)
open local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot (product_left)
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs sixteen16 queryWord bf read_bf supported16 supported32 supportedUntyped canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open local_mla_fa4_hd256_absorb_sink_wgrad.ZeroDot (bf16)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open Arithmetic (withBf16Add withBf16Negate)
open GradientModel (withLiterals)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 9200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices
attribute [local irreducible] VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values

private def leftOffset (a b : Nat) : Nat :=
  let flat := a * 576 + b
  flat / 73728 % 2 * 73728 + flat / 576 % 128 * 576 + b % 576

private def rightOffset (a b : Nat) : Nat := (((a % (576)) * (512)) + (b % (512)))

private theorem left_fits (a b : Nat) : leftOffset a b < 147456 := by
  dsimp only [leftOffset]
  omega

private theorem right_fits (a b : Nat) : rightOffset a b < 294912 := by
  unfold rightOffset
  omega

set_option maxHeartbeats 2300000 in
private theorem word (rest : Algebra Word) (rows cols : Nat) (s : State Word)
    (axes : Axes rows cols s) (colsFit : cols ≤ 512) (hasRow : 0 < rows) (hasCol : 0 < cols)
    (left : s.mem "candidate_vcat_12" 0 = bf nan16) :
    (evaluate rest rows cols s axes).val.mem "candidate_vmm_9" 0 = bf nan16 := by
  let i : TileIndex [rows, cols] := (⟨0, hasRow⟩, ⟨0, hasCol⟩, PUnit.unit)
  have first : address i = 0 := rfl
  rw [← first]
  simp only [evaluate]
  refine (State.scatter_readback "candidate_vmm_9" (@address rows cols) _ _ i
    (injective rows cols colsFit)).trans ?_
  try dsimp only
  let lhs : Values Word .bf16 [rows, 576] := fun j => (s.mem "candidate_vcat_12" (leftOffset j.1.val j.2.1.val)).read .bf16
  let rhs : Values Word .bf16 [576, cols] :=
    fun j => (s.mem "candidate_vto_copy_3" (rightOffset j.1.val j.2.1.val)).read .bf16
  have initial : FP.mul .ieeeValue
      (FP.cast .fp32 .ieeeValue (lhs (i.1, 0, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (rhs (0, i.2.1, PUnit.unit)).bf) = nan32 := by
    simp only [lhs, i, leftOffset, Fin.val_zero, Fin.val_mk, Nat.zero_mul, Nat.zero_add, Nat.zero_div,
      Nat.zero_mod, left, read_bf, FP.PermutePair.store16]
    rw [show FP.cast .fp32 .ieeeValue nan16 = nan32 by decide +kernel]
    exact product_left _
  let engine := local_mla_fa4_absorb_sink_fwd.Model.primitive
    (withBf16Sums (withLog (withBf16Add (withBf16Negate (withLiterals rest)))))
  let observed := SparseCandidateLatentDot.first_nan (k := 575) engine lhs rhs i initial
  exact observed

attribute [local irreducible] evaluate prepare local_mla_fa4_hd256_absorb_dx.Kernels.candidate in
theorem execute (rest : Algebra Word) (s : State Word)
    (left : s.mem "candidate_vcat_12" 0 = bf nan16) :
    ∃ t, Trace (machine rest) caps ((local_mla_fa4_hd256_absorb_dx.Kernels.candidate.surfaceBody.drop 887).take 8) s t ∧
      t.mem "candidate_vmm_9" 0 = bf nan16 := by
  let a := prepare rest 256 512 s
  let axes := prepared rest 256 512 s
  let t := evaluate rest 256 512 a.val axes
  have addresses : Trace (machine rest) caps (axesCode 256 512) s a.val :=
    ⟨a.property, prepare_safe rest 256 512 s⟩
  have dot : Trace (machine rest) caps (matCode 256 512) a.val t.val :=
    ⟨t.property, safe rest 256 512 a.val axes (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have checked : Trace (machine rest) caps (code 256 512).surfaceBody s t.val :=
    List.take_append_drop 3 (code 256 512).surfaceBody ▸ addresses.concat dot
  have same : a.val.mem = s.mem := by unfold a prepare; rfl
  have left' : a.val.mem "candidate_vcat_12" 0 = bf nan16 :=
    (congrFun (congrFun same "candidate_vcat_12") 0).trans left
  exact ⟨t.val, pin checked source,
    word rest 256 512 a.val axes (Nat.le_refl _) (by decide) (by decide) left'⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_vs_nonabsorb_dx.SparseKeyInputDot
