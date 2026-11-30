import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ControlScale
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.LogitReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp read_fp canonical_fp32_load)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity positiveInfinity)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open LogitReadback (Packed)
open ControlScale

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

private abbrev score := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)

def Flags (s : State Word) (region : RegionName) (value : Bool) : Prop :=
  ∀ group : Fin 8, s.mem region group.val = Cell.mk .bool value

private theorem packed_index (i : Fin 8) : i.val / 8 % 256 * 8 + i.val % 8 = i.val := by
  have sized := i.isLt
  omega

theorem logit_is_finite (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (logit : Packed s "candidate_vcat_3" score) :
    Flags (LogitsIsNegInf.evaluate (primitive rest) rows s).val "candidate_visneginf" Bool.false := by
  intro i
  simp only [LogitsIsNegInf.evaluate]
  rw [dense_at rows "candidate_visneginf" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ControlScale.ieee_eq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [packed_index i, logit i, read_fp]
  exact congrArg (Cell.mk .bool) (by decide +kernel : FP.eq .ieeeValue score negativeInfinity = Bool.false)

theorem scale_not_neg_inf (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (scale : Packed s "candidate_vlogaddexp" positiveInfinity) :
    Flags (ScaleIsNegInf.evaluate (primitive rest) rows s).val "candidate_visneginf_1" Bool.false := by
  intro i
  simp only [ScaleIsNegInf.evaluate]
  rw [dense_at rows "candidate_visneginf_1" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ControlScale.ieee_eq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [packed_index i, scale i, read_fp]
  exact congrArg (Cell.mk .bool) (by decide +kernel :
    FP.eq .ieeeValue positiveInfinity negativeInfinity = Bool.false)

theorem both_false (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (left : Flags s "candidate_visneginf" Bool.false)
    (right : Flags s "candidate_visneginf_1" Bool.false) :
    Flags (BothNegInf.evaluate (primitive rest) rows s).val "candidate_vbitwise_and" Bool.false := by
  intro i
  simp only [BothNegInf.evaluate]
  rw [dense_at rows "candidate_vbitwise_and" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ControlScale.ieee_eq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [packed_index i, left i, right i]
  rfl

theorem pick_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (guard : Flags s "candidate_vbitwise_and" Bool.false)
    (factor : Packed s "candidate_vexp" zero32) :
    Packed (PickScale.evaluate (primitive rest) rows s).val "candidate_vwhere" zero32 := by
  intro i
  simp only [PickScale.evaluate]
  rw [dense_at rows "candidate_vwhere" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ControlScale.ieee_eq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [packed_index i, guard i, factor i]
  rfl

#axiomsClean logit_is_finite
#axiomsClean scale_not_neg_inf
#axiomsClean both_false
#axiomsClean pick_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ControlReadback
