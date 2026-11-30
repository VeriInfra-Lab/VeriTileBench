import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ScoreWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Arithmetic
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section

def blockRow (j : Fin 16384) : Fin 128 := ⟨j.val/128,by have h:=j.isLt; omega⟩
def blockKey (j : Fin 16384) : Fin 128 := ⟨j.val%128,Nat.mod_lt _ (by decide)⟩

theorem offset_for_block (j : Fin 16384) :
    qkOccurrence (blockRow j) (blockKey j)=j := by
  apply Fin.ext
  change j.val / 128 * 128 + j.val % 128 = j.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod j.val 128

theorem block_copy_address (j : Fin 16384) :
    j.val / 65536 % 2 * 65536 + j.val / 16384 % 4 * 16384 +
      j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega
theorem block_mask_address (j : Fin 16384) :
    j.val / 65536 % 2 * 16384 + j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega
theorem block_triangle_address (j : Fin 16384) :
    j.val / 128 % 128 * 128 + j.val % 128 = j.val := by
  have hj:=j.isLt
  omega

theorem candidate_block_masked (j : Fin 16384) :
    decide ((j.val : Int) % 128 > (j.val : Int) / 128 % 128)= !visible (j.val/128) (j.val%128) := by
  have hj:=j.isLt
  by_cases keep : j.val%128≤j.val/128
  · have hidden : ¬((j.val : Int) % 128 > (j.val : Int) / 128 % 128) := by omega
    simp [visible,keep,hidden]
  · have hidden : (j.val : Int) % 128 > (j.val : Int) / 128 % 128 := by omega
    simp [visible,keep,hidden]

theorem stored_causal (rest : Algebra Carrier) (row key : Nat) :
    (selected rest).cast (some .fp32) .real .real
      (if !visible row key then (selected rest).negInf else value32 score32)=
      value32 (causalScore row key) := by
  cases h : visible row key
  · simp only [h,Bool.not_false,if_true,causalScore,Bool.false_eq_true,if_false]
    rfl
  · simp only [h,Bool.not_true,Bool.false_eq_true,if_false,causalScore,if_true]
    rfl

#axiomsClean offset_for_block
#axiomsClean stored_causal
end
end VeriTile.Triton.FP.TEMlaPair.Forward
