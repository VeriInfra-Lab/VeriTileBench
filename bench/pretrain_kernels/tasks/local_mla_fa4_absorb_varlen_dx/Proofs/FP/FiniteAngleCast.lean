import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.FiniteAngleTable
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricPrecision

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngleCast

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp bf read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_varlen_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricPrecision (evaluate)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
  (primitive exact_narrow cosine_finite sine_finite)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def FiniteMemory (s : State Word) (region : RegionName) (size : Nat) : Prop :=
  ∀ i, i < size → ∃ value : FP.Value .bf16, s.mem region i = bf value ∧
    ∃ sign magnitude, value.decode = .finite sign magnitude

theorem narrow_finite (sine : Bool) (i : Nat) :
    ∃ sign magnitude,
      (FP.cast .bf16 .ieeeValue (AngleTrig.word sine (FiniteAngleTable.word i))).decode =
        .finite sign magnitude := by
  obtain ⟨q, h⟩ := FiniteAngleTable.finite i
  cases sine
  · exact cosine_finite h
  · exact sine_finite h

theorem narrowed (rest : Algebra Word) (s : State Word) (input output : RegionName) (sine : Bool)
    (data : ∀ i : Nat, i < 8192 → ∃ j : Fin 8192,
      s.mem input i = fp (AngleTrig.word sine (FiniteAngleTable.word j.val))) :
    FiniteMemory (evaluate (primitive rest) 8192 input output Bool.true s).val output 8192 := by
  intro i inside
  obtain ⟨j, word⟩ := data i inside
  refine ⟨FP.cast .bf16 .ieeeValue (AngleTrig.word sine (FiniteAngleTable.word j.val)), ?_,
    narrow_finite sine j.val⟩
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  simp only [evaluate]
  rw [dense_at 8192 output _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, word, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest none _)

#axiomsClean narrow_finite
#axiomsClean narrowed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.FiniteAngleCast

