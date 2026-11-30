import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.ScaleValues
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_epilogue_fwd.Proofs.FP.LogitReadback
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ValueReadback

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ValueReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16 minus16 minus64 store16 store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp canonical_fp32_load zero_ones)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.ValueReadback
  (ZeroProducts mul_read_zero)
open LogitReadback (Packed)
open ScaleValues

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

private abbrev primitive (rest : Algebra Word) :=
  VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_fwd.Model.primitive
    (EpilogueWords.with_log_and_exp rest)

def Vanishes (s : State Word) : Prop :=
  ∀ i < 4096, FP.mul .ieeeValue ((s.mem "candidate_vto_copy_33" i).read .real).f32 zero32 = zero32

private theorem index_at_first_query (i : Nat) (first : i < 4096) :
    i / 4096 % 256 * 4096 + i / 512 % 8 * 512 + i % 512 = i := by
  omega

theorem widen_vanishes (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (finite : ZeroProducts s "candidate_vcat_2" 1048576) :
    Vanishes (WidenValues.evaluate (primitive rest) rows s).val := by
  intro i inside
  simp only [WidenValues.evaluate]
  rw [dense_at rows "candidate_vto_copy_33" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [index_at_first_query i inside]
  change FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((s.mem "candidate_vcat_2" i).read .bf16).bf) zero32 = zero32
  simpa only [zero_ones.2.2.2.2.2.1] using mul_read_zero (finite i (by omega))

theorem zeroed_values (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (values : Vanishes s) (scale : Packed s "candidate_vwhere" zero32) :
    MemoryAs (MultiplyScale.evaluate (primitive rest) rows s).val "candidate_vmul_22" 4096
      (fun _ => fp zero32) := by
  intro i inside
  let group : Fin 8 := ⟨i / 512 % 8, Nat.mod_lt _ (by decide)⟩
  have factor : i / 4096 % 256 * 8 + i / 512 % 8 = group.val := by
    dsimp only [group]
    omega
  simp only [MultiplyScale.evaluate]
  rw [dense_at rows "candidate_vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [index_at_first_query i inside, factor, scale group, read_fp]
  exact congrArg fp (values i inside)

theorem narrow_zero (rest : Algebra Word) (rows : Nat) (s : State Word) (fits : 4096 ≤ rows)
    (zeros : MemoryAs s "candidate_vmul_22" 4096 (fun _ => fp zero32)) :
    MemoryAs (NarrowValues.evaluate (primitive rest) rows s).val "candidate_vto_copy_34" 4096
      (fun _ => bf plus16) := by
  intro i inside
  simp only [NarrowValues.evaluate]
  rw [dense_at rows "candidate_vto_copy_34" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [index_at_first_query i inside, zeros i inside, read_fp]
  change Cell.mk .bf16
    (if (0 : BitVec 64) = minus64 then store16 minus16
      else store16 (FP.cast .bf16 .ieeeValue zero32)) = bf plus16
  rw [if_neg (show (0 : BitVec 64) ≠ minus64 by decide +kernel)]
  exact congrArg bf (by decide +kernel)

#axiomsClean widen_vanishes
#axiomsClean zeroed_values
#axiomsClean narrow_zero

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_sink_epilogue_fwd.ValueReadback
