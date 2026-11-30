import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.ScoreAddresses
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.FA4MLA.Prefill
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000
attribute [local irreducible] List.finRange TileShape.allIndices

theorem bf16_scores_from_lanes {rows cols lanes : Nat} (depth : 0 < lanes)
    (a : Values Word .bf16 [rows,lanes]) (b : Values Word .bf16 [lanes,cols]) (row : Fin rows) (col : Fin cols)
    (leftWord : ∀ lane : Fin lanes, (a (row,lane,PUnit.unit)).bf=finiteWord (lane.val=0))
    (rightWord : ∀ lane : Fin lanes, (b (lane,col,PUnit.unit)).bf=finiteWord (col.val=1 ∧ lane.val=0)) :
    FP.cast .bf16 .ieeeValue (dotWords16 a b (row,col,PUnit.unit)) =
      (if col.val=1 then positiveInf16 else plus16) := by
  let product (lane : Fin lanes) := FP.mul .ieeeValue
    (FP.cast .fp32 .ieeeValue ((a (row,lane,PUnit.unit)).bf))
    (FP.cast .fp32 .ieeeValue ((b (lane,col,PUnit.unit)).bf))
  have exactProduct (lane : Fin lanes) : product lane =
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (finiteWord (lane.val=0)))
        (FP.cast .fp32 .ieeeValue (finiteWord (col.val=1 ∧ lane.val=0))) := by
    simp only [product,leftWord,rightWord]
  have noneWhen (lane : Fin lanes) (small : ¬ (col.val=1 ∧ lane.val=0)) : product lane=zero32 := by
    simp only [exactProduct,finiteWord,if_neg small]
    by_cases h : lane.val=0
    · rw [if_pos h]
      decide +kernel
    · rw [if_neg h]
      decide +kernel
  change FP.cast .bf16 .ieeeValue
    ((List.finRange lanes).foldl (fun acc j=>FP.add .ieeeValue acc (product j)) zero32) = _
  by_cases target : col.val=1
  · let first : Fin lanes := ⟨0,depth⟩
    have one : product first=positiveInfinity := by
      rw [exactProduct]
      simp only [finiteWord,target,first,Fin.val_mk,eq_self,if_true,and_self]
      exact saturated_product.1
    have others : ∀ lane : Fin lanes, lane≠first → product lane=zero32 := by
      intro lane different
      exact noneWhen lane (fun hit=>different (Fin.ext hit.2))
    rw [isolated_overflow product first one others,if_pos target,saturated_product.2.1]
  · have allZero : ∀ lane, product lane=zero32 := fun lane=>noneWhen lane (fun hit=>target hit.1)
    rw [zero_products product allZero,if_neg target]
    decide +kernel

#axiomsClean bf16_scores_from_lanes

end
end VeriTile.Triton.FP.FA4MLA.Prefill
