import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.SinkLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.CombineLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.EpilogueWords
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogitReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp read_bf witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.FA4MLA (negativeInfinity positiveInfinity)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_sink_fwd
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CombineLogits

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private abbrev score := VeriTile.Triton.FP.NonAbsorbWideScore.scaledScore
private abbrev M := EpilogueWords.backend
private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)

def Packed (s : State Word) (region : RegionName) (word : FP.Value .fp32) : Prop :=
  ∀ g : Fin 8, s.mem region g.val = fp word

def Reduced (s : State Word) (region : RegionName) : Prop :=
  ∀ g : Fin 8, s.mem region (g.val * 128) = fp score

private theorem first_query (i : Fin 8) : i.val / 8 % 256 * 8 + i.val % 8 = i.val := by
  have group := i.isLt
  omega

theorem concat_logits (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (known : Reduced s "candidate_vlogsumexp") :
    Packed (ConcatLogits.evaluate (primitive rest) rows s).val "candidate_vcat_3" score := by
  intro i
  have inside := i.isLt.trans_le fits
  simp only [ConcatLogits.evaluate]
  rw [dense_at rows "candidate_vcat_3" _ _ i.val inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have query : i.val / 8 % 256 = 0 := by have ht := i.isLt; omega
  have group : i.val % 8 = i.val := Nat.mod_eq_of_lt i.isLt
  have offset : i.val / 8 = 0 := Nat.div_eq_of_lt i.isLt
  simp only [query, group, offset, Fin.val_mk, Nat.sub_zero, Nat.zero_mod, Nat.add_zero,
    if_pos (by decide : 0 < 128)]
  rw [known i, read_fp]
  rfl

theorem widen_sink (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (sink : MemoryAs s "candidate_vto_copy_14" 8 (fun _ => bf SinkLogits.negativeInf16)) :
    Packed (WidenSink.evaluate (primitive rest) rows s).val "candidate_vto_copy_32" negativeInfinity := by
  intro i
  simp only [WidenSink.evaluate]
  rw [dense_at rows "candidate_vto_copy_32" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [sink _ i.isLt, read_bf]
  rfl

private theorem model_cast_same (M : Algebra Word) (p : Option ComputeDType) (value : Word) :
    (VeriTile.Triton.FP.NonAbsorbWideScore.model M).cast p .real .real value = value :=
  VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same
    (VeriTile.Triton.FP.NonAbsorbWideScore.arithmetic M) p .real value

theorem log_add_exp (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (scoreRead : Packed s "candidate_vcat_3" score)
    (sinkRead : Packed s "candidate_vto_copy_32" negativeInfinity) :
    Packed (LogAddExp.evaluate (primitive rest) rows s).val "candidate_vlogaddexp" positiveInfinity := by
  intro i
  simp only [LogAddExp.evaluate]
  rw [dense_at rows "candidate_vlogaddexp" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_query i, Nat.mod_eq_of_lt i.isLt, scoreRead i, sinkRead i, read_fp, read_fp]
  rw [model_cast_same]
  exact congrArg (Cell.mk .real) (EpilogueWords.logaddexp_at_query rest (some .fp32))

theorem subtract_scale (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (scoreRead : Packed s "candidate_vcat_3" score)
    (logRead : Packed s "candidate_vlogaddexp" positiveInfinity) :
    Packed (SubtractScale.evaluate (primitive rest) rows s).val "candidate_vsub_4" negativeInfinity := by
  intro i
  simp only [SubtractScale.evaluate]
  rw [dense_at rows "candidate_vsub_4" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_query i, scoreRead i, logRead i, read_fp, read_fp]
  exact congrArg fp EpilogueWords.epilogue_rounding.2.2.1

theorem exponential (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 8 ≤ rows)
    (difference : Packed s "candidate_vsub_4" negativeInfinity) :
    Packed (Exponential.evaluate (primitive rest) rows s).val "candidate_vexp" zero32 := by
  intro i
  simp only [Exponential.evaluate]
  rw [dense_at rows "candidate_vexp" _ _ i.val (i.isLt.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_query i, difference i, read_fp]
  exact congrArg (Cell.mk .real) (EpilogueWords.exp_negative_infinity rest none)

#axiomsClean concat_logits
#axiomsClean widen_sink
#axiomsClean log_add_exp
#axiomsClean subtract_scale
#axiomsClean exponential

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.LogitReadback
