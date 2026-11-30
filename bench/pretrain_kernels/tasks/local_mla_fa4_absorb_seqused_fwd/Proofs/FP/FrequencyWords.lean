import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.FrequencyCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FrequencyWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp model witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open FrequencyCode
open local_mla_fa4_te_rope_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore (mapped_literals)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

def OriginLanes (s : State Word) (region : RegionName) (word : Fin 32 → FP.Value .fp32) : Prop :=
  ∀ i : Fin 32, s.mem region i.val = fp (word i)

private def frequency (i : Fin 32) : FP.Value .fp32 := FP.div .ieeeValue one32 (AngleWords.power i)

private theorem frequency_ones : ∀ i : Fin 32,
    FP.mul .ieeeValue (frequency i) one32 = frequency i := by decide +kernel

theorem exponents (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows) :
    OriginLanes (Exponent.evaluate (primitive rest) rows s).val "vdiv" AngleWords.powerExponent := by
  intro i
  simp only [Exponent.evaluate]
  rw [dense_at rows "vdiv" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  simp only [AngleWords.cast_same, AngleWords.literal_two, AngleWords.literal_sixty_four]
  exact congrArg fp (AngleWords.rotary_exponent i)

theorem powers (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : OriginLanes s "vdiv" AngleWords.powerExponent) :
    OriginLanes (Power.evaluate (primitive rest) rows s).val "vpow_1" AngleWords.power := by
  intro i
  simp only [Power.evaluate]
  rw [dense_at rows "vpow_1" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input i, read_fp]
  simp only [AngleWords.cast_same, AngleWords.literal_base]
  exact congrArg (Cell.mk .real) (AngleWords.power_at_exponent rest (some .fp32) i)

theorem reciprocals (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : OriginLanes s "vpow_1" AngleWords.power) :
    OriginLanes (Reciprocal.evaluate (primitive rest) rows s).val "vreciprocal" frequency := by
  intro i
  simp only [Reciprocal.evaluate]
  rw [dense_at rows "vreciprocal" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  simp only [input i, read_fp, AngleWords.cast_same, (mapped_literals (primitive rest) _).2.2.1]
  rfl

theorem frequencies (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 32 ≤ rows)
    (input : OriginLanes s "vreciprocal" frequency) :
    OriginLanes (Frequency.evaluate (primitive rest) rows s).val "vmul_7" frequency := by
  intro i
  simp only [Frequency.evaluate]
  rw [dense_at rows "vmul_7" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [input i, read_fp]
  rw [(mapped_literals (primitive rest) _).2.2.1]
  exact congrArg fp (frequency_ones i)

#axiomsClean exponents
#axiomsClean powers
#axiomsClean reciprocals
#axiomsClean frequencies
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.FrequencyWords
