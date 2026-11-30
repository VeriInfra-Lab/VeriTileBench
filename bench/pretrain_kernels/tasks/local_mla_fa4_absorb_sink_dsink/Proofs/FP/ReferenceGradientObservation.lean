import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.ReferenceGradientSteps
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.NaNGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientObservation

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf read_fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open ReferenceGradientSteps (backend evaluate layout)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

theorem derivative_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 128 < rows)
    (probability : s.mem "vsoftmax" 128 = fp (FP.Value.qNaN .fp32)) :
    (evaluate rest rows .differentiate s).val.mem "vsoftmax_backward_data" 128 =
      fp (FP.Value.qNaN .fp32) := by
  simp only [evaluate]
  rw [dense_at rows "vsoftmax_backward_data" _ _ 128 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : 128 / 132096 % 2 * 132096 + 128 / 16512 % 8 * 16512 +
        128 / 129 % 128 * 129 + 128 % 129 = 128 := by decide
  rw [address, probability, read_fp]
  exact congrArg fp (NaNGradient.nan_probability _ _)

#axiomsClean derivative_word

theorem narrow_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 128 < rows)
    (derivative : s.mem "vsoftmax_backward_data" 128 = fp (FP.Value.qNaN .fp32)) :
    (evaluate rest rows .narrow s).val.mem "vto_copy_26" 128 =
      bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at rows "vto_copy_26" _ _ 128 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : 128 / 132096 % 2 * 132096 + 128 / 16512 % 8 * 16512 +
        128 / 129 % 128 * 129 + 128 % 129 = 128 := by decide
  rw [address, derivative, read_fp]
  exact congrArg bf NaNGradient.narrowed

#axiomsClean narrow_word

private theorem fold_from_first_nan (read : Fin 256 → FP.Value .bf16)
    (known : read 0 = FP.Value.qNaN .bf16) :
    (List.finRange 256).foldl (fun acc lane => FP.add .ieeeValue acc (read lane)) plus16 =
      FP.Value.qNaN .bf16 := by
  rw [← List.foldl_map]
  apply NaNGradient.bf16_sum_with_nan
  exact List.mem_map.mpr ⟨(0 : Fin 256), by simp, known⟩

#axiomsClean fold_from_first_nan

theorem sum_word (rest : Algebra Word) (s : State Word) (rows : Nat) (live : 0 < rows)
    (derivative : s.mem "vto_copy_26" 128 = bf (FP.Value.qNaN .bf16)) :
    (evaluate rest rows .sum s).val.mem "vsum_1" 0 = bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at rows "vsum_1" _ _ 0 live]
  have cast_same (word : Word) : (backend rest).cast none .bf16 .bf16 word = word :=
    VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same
      (VeriTile.Triton.FP.NonAbsorbWideScore.arithmetic
        (VeriTile.Triton.FP.FA4Shape.withBf16Sums rest)) none .bf16 word
  rw [cast_same]
  let read (lane : Fin 256) : FP.Value .bf16 :=
    let index := VeriTile.Triton.FP.PermuteProbabilityPair.reduceIndex (shape := [rows, 256])
      1 Bool.false (⟨0, live⟩, PUnit.unit) lane
    ((s.mem "vto_copy_26"
      (index.2.1.val / 128 % 2 * 132096 + index.1.val * 16512 + index.2.1.val % 128 * 129 + 128)).read .bf16).bf
  have known : read 0 = FP.Value.qNaN .bf16 := by
    have index_zero :
        VeriTile.Triton.FP.PermuteProbabilityPair.reduceIndex (shape := [rows, 256])
          1 Bool.false (⟨0, live⟩, PUnit.unit) (0 : Fin 256) =
        ((⟨0, live⟩ : Fin rows), (0 : Fin 256), PUnit.unit) := rfl
    simp only [read, index_zero, Fin.val_mk, Fin.val_zero, Nat.zero_div, Nat.zero_mod,
      Nat.zero_mul, Nat.zero_add]
    rw [derivative, read_bf] <;> rfl
  exact congrArg bf (fold_from_first_nan read known)

#axiomsClean sum_word

theorem store_word (rest : Algebra Word) (s : State Word)
    (derivative : s.mem "vsum_1" 0 = bf (FP.Value.qNaN .bf16)) :
    (evaluate rest 8 .store s).val.mem "out" 0 = bf (FP.Value.qNaN .bf16) := by
  simp only [evaluate]
  rw [dense_at 8 "out" _ _ 0 (by decide), derivative, read_bf] <;> rfl

#axiomsClean store_word

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_dsink.ReferenceGradientObservation
