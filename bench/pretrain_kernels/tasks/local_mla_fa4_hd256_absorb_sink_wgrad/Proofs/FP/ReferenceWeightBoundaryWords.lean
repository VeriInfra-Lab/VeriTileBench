import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceWeightBoundaries
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceWeightBoundaryWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.FA4Shape (withBf16Sums)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_absorb_sink_dsink.ReferenceOutput (primitive)
open ReferenceWeightBoundaries (evaluate joinEvaluate joinFinish)

noncomputable section
set_option maxRecDepth 33000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev nan := bf (FP.Value.qNaN .bf16)

private abbrev configured (rest : Algebra Word) := withBf16Sums (primitive (withKeyWidth rest))

private theorem scale_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows) (known : s.mem "vto_copy_26" 0 = nan) :
    (evaluate (configured rest) rows .scale s).val.mem "vmul_21" 0 = nan := by
  simp only [evaluate]
  rw [dense_at rows "vmul_21" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have atZero : 0 / 131072 % 2 * 132096 + 0 / 16384 % 8 * 16512 + 0 / 128 % 128 * 129 + 0 % 128 = 0 := by decide
  rw [atZero, known, read_bf]
  rfl

private theorem join_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows) (known : s.mem "vbmm_4" 0 = nan) :
    (evaluate (configured rest) rows .join s).val.mem "vcat_5" 0 = nan := by
  simp only [evaluate, joinEvaluate, joinFinish]
  rw [dense_at rows "vcat_5" _ _ 0 live]
  rw [WeightJoinInput.first_word rows _ live]
  change Cell.mk .bf16 ((ReferenceProbabilities.arithmetic rest).cast none .bf16 .bf16
    ((s.mem "vbmm_4" 0).read .bf16)) = nan
  rw [known, read_bf]
  rfl

private theorem write_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows) (known : s.mem "vmm_6" 0 = nan) :
    (evaluate (configured rest) rows .write s).val.mem "out" 0 = nan := by
  simp only [evaluate]
  rw [dense_at rows "out" _ _ 0 live]
  have address : 0 / 512 % 3584 * 512 + 0 % 512 = 0 := by decide +kernel
  simp only [Fin.val_mk, address]
  rw [known, read_bf]
  try rfl

attribute [local irreducible] evaluate Kernels.original in
theorem scale (rest : Algebra Word) (s : State Word) (known : s.mem "vto_copy_26" 0 = nan) :
    ∃ t, Trace (ReferenceProbabilities.arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 374).take 5) s t ∧ t.mem "vmul_21" 0 = nan :=
  ⟨(evaluate (configured rest) 262144 .scale s).val, ReferenceWeightBoundaries.execute (configured rest) .scale s,
    scale_word rest s 262144 (by decide) known⟩

attribute [local irreducible] evaluate Kernels.original in
theorem join (rest : Algebra Word) (s : State Word) (known : s.mem "vbmm_4" 0 = nan) :
    ∃ t, Trace (ReferenceProbabilities.arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 383).take 5) s t ∧ t.mem "vcat_5" 0 = nan :=
  ⟨(evaluate (configured rest) 917504 .join s).val, ReferenceWeightBoundaries.execute (configured rest) .join s,
    join_word rest s 917504 (by decide) known⟩

attribute [local irreducible] evaluate Kernels.original in
theorem write (rest : Algebra Word) (s : State Word) (known : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (ReferenceProbabilities.arithmetic rest) WitnessInput.bounds
      ((Kernels.original.surfaceBody.drop 396).take 4) s t ∧ t.mem "out" 0 = nan :=
  ⟨(evaluate (configured rest) 1835008 .write s).val, ReferenceWeightBoundaries.execute (configured rest) .write s,
    write_word rest s 1835008 (by decide) known⟩

#axiomsClean scale
#axiomsClean join
#axiomsClean write
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceWeightBoundaryWords
