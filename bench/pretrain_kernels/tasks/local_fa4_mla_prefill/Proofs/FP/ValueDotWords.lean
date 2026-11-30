import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.DotWords
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.Outputs

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem nan_value_dot {rows cols lanes : Nat} (depth : 0 < lanes)
    (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols])
    (row : Fin rows) (col : Fin cols)
    (probability : ∀ j : Fin lanes, (a (row,j,PUnit.unit)).bf = nan16)
    (value : ∀ j : Fin lanes, (b (j,col,PUnit.unit)).bf = plus16) :
    dotWords16 a b (row,col,PUnit.unit) = nan32 := by
  unfold dotWords16
  apply nan_products _ depth
  intro j
  rw [probability j,value j]
  decide +kernel

theorem finite_value_dot {rows cols lanes : Nat}
    (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols])
    (row : Fin rows) (col : Fin cols)
    (probability : ∀ j : Fin lanes, (a (row,j,PUnit.unit)).bf = (if j.val=0 then unit16 else plus16))
    (value : ∀ j : Fin lanes, (b (j,col,PUnit.unit)).bf = plus16) :
    dotWords16 a b (row,col,PUnit.unit) = zero32 := by
  unfold dotWords16
  apply zero_products
  intro j
  rw [probability j,value j]
  by_cases first : j.val=0 <;> simp only [first,if_true,if_false] <;> decide +kernel

theorem zero_fp32_dot {rows cols lanes : Nat}
    (a : Values Word .real [rows,lanes]) (b : Values Word .real [lanes,cols])
    (row : Fin rows) (col : Fin cols)
    (finite : ∀ j : Fin lanes, (a (row,j,PUnit.unit)).f32 = zero32 ∨
      (a (row,j,PUnit.unit)).f32 = largest32)
    (value : ∀ j : Fin lanes, (b (j,col,PUnit.unit)).f32 = zero32) :
    dotWords32 a b (row,col,PUnit.unit) = zero32 := by
  unfold dotWords32
  apply zero_products
  intro j
  rw [value j]
  rcases finite j with zero | large
  · rw [zero]
    decide +kernel
  · rw [large]
    decide +kernel

#axiomsClean nan_value_dot
#axiomsClean finite_value_dot
#axiomsClean zero_fp32_dot
end
end VeriTile.Triton.FP.FA4MLA.Prefill
