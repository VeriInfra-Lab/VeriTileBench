import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.PositionGather

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PositionReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_seqused_fwd.PositionGather (evaluate)

noncomputable section
set_option maxRecDepth 24500
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private theorem signed_multiple (x width : Int) :
    (if x < 0 then -(width * ((-x) / width)) else width * (x / width)) = width * x.tdiv width := by
  by_cases nonnegative : 0 ≤ x
  · rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg nonnegative]
  · have divided : x.tdiv width = -((-x) / width) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x by omega), Int.neg_tdiv, Int.neg_neg]
    rw [if_pos (by omega), divided, Int.mul_neg]

private theorem signed_sum_multiple (x y width : Int) :
    (if x + y < 0 then -(width * ((-y + -x) / width)) else width * ((x + y) / width)) =
      width * (x + y).tdiv width := by
  rw [← Int.neg_add, Int.add_comm y x]
  exact signed_multiple (x + y) width

private theorem signed_sub_multiple (x y width : Int) :
    (if x < y then -(width * ((y - x) / width)) else width * ((x - y) / width)) =
      width * (x - y).tdiv width := by
  have cmp : (x - y < 0) = (x < y) := propext (by omega)
  simpa only [cmp, Int.neg_sub] using signed_multiple (x - y) width

private theorem bounded_index (row col : Int) :
    (((row.tmod 288).tmod 288) * 64 + (col.tmod 64).tmod 64).toNat < 18432 := by
  have rowLimit := Int.tmod_lt_of_pos (row.tmod 288) (show 0 < (288 : Int) by decide)
  have colLimit := Int.tmod_lt_of_pos (col.tmod 64) (show 0 < (64 : Int) by decide)
  omega

theorem gather (rest : Algebra Word) (rows : Nat) (positions input output : RegionName) (s : State Word)
    (words : Nat → FP.Value .fp32) (data : MemoryAs s input 18432 (fun i => fp (words i))) :
    ∀ i, i < rows → ∃ x : Fin 18432, (evaluate rest rows positions input output s).val.mem output i =
      fp (words x.val) := by
  intro i inside
  simp only [evaluate]
  rw [dense_at rows output _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  simp only [Int.neg_mul, signed_sum_multiple, signed_multiple, signed_sub_multiple]
  simp only [← Int.tmod_def]
  have read (addr : Nat) (fit : addr < 18432) :
      ∃ x : Fin 18432, Cell.mk .real ((s.mem input addr).read .real) = fp (words x.val) := by
    refine ⟨⟨addr, fit⟩, ?_⟩
    rw [data addr fit, read_fp]
    rfl
  apply read
  exact bounded_index _ _

#axiomsClean gather

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PositionReadback
