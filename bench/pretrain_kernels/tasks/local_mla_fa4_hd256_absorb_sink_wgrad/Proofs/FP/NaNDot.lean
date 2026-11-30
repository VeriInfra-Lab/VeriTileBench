import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Dots
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_dsink.Proofs.FP.NaNGradient

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.FA4MLA (foldl_words)
open VeriTile.Triton.FP.NonAbsorbWideScore (arithmetic bf dot_zero_literal model)
open local_triton_router_cast.SourceGraph.Graph (values scalar)
open local_mla_fa4_absorb_sink_dsink.NaNGradient (sum_with_nan narrowed widened)

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev nan := FP.Value.qNaN .fp32

theorem product_left (other : FP.Value .fp32) :
    FP.mul .ieeeValue nan other = nan := by
  unfold FP.mul
  cases (FP.prepare .ieeeValue other).decode <;> rfl

theorem product_right (other : FP.Value .fp32) :
    FP.mul .ieeeValue other nan = nan := by
  unfold FP.mul
  cases (FP.prepare .ieeeValue other).decode <;> rfl

private theorem fp32_dot {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m, k]) (right : Values Word .bf16 [k, n])
    (i : TileIndex [m, n]) (lane : Fin k)
    (nanProduct : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1, lane, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (lane, i.2.1, PUnit.unit)).bf) = nan) :
    values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i = store32 nan := by
  rcases i with ⟨row, col, ⟨⟩⟩
  simp only [values, dot_zero_literal]
  let term (l : Fin k) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue (left (row, l, PUnit.unit)).bf)
    (FP.cast .fp32 .ieeeValue (right (l, col, PUnit.unit)).bf)
  refine (foldl_words (List.finRange k) term zero32).trans (congrArg store32 ?_)
  rw [← List.foldl_map]
  exact sum_with_nan _ (List.mem_map.mpr ⟨lane, by simp, nanProduct⟩) zero32

theorem from_left {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m, k]) (right : Values Word .bf16 [k, n])
    (i : TileIndex [m, n]) (lane : Fin k)
    (word : left (i.1, lane, PUnit.unit) = store16 (FP.Value.qNaN .bf16)) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (FP.Value.qNaN .bf16) := by
  have nanProduct : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1, lane, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (lane, i.2.1, PUnit.unit)).bf) = nan := by
    rw [word]
    change FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.Value.qNaN .bf16)) _ = nan
    rw [widened]
    exact product_left _
  rw [fp32_dot rest left right i lane nanProduct]
  exact congrArg bf narrowed

theorem from_right {m k n : Nat} (rest : Algebra Word)
    (left : Values Word .bf16 [m, k]) (right : Values Word .bf16 [k, n])
    (i : TileIndex [m, n]) (lane : Fin k)
    (word : right (lane, i.2.1, PUnit.unit) = store16 (FP.Value.qNaN .bf16)) :
    Cell.mk .bf16 ((model rest).cast none .fp32 .bf16
      (values (scalar (arithmetic rest)) .bf16 .bf16 [] left right i)) = bf (FP.Value.qNaN .bf16) := by
  have nanProduct : FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (left (i.1, lane, PUnit.unit)).bf)
      (FP.cast .fp32 .ieeeValue (right (lane, i.2.1, PUnit.unit)).bf) = nan := by
    rw [word]
    change FP.mul .ieeeValue _ (FP.cast .fp32 .ieeeValue (FP.Value.qNaN .bf16)) = nan
    rw [widened]
    exact product_right _
  rw [fp32_dot rest left right i lane nanProduct]
  exact congrArg bf narrowed

#axiomsClean from_left
#axiomsClean from_right
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_sink_wgrad.NaNDot
