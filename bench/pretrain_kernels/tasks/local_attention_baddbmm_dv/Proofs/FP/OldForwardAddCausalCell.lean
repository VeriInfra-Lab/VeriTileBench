import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapAdd
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] oldForwardAddRun

theorem oldForwardAdd_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (inside : g.val*16384+q.val*128+j.val < n)
    (word0 : (s.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.false Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/16)*16384+q.val*128+j.val)).read .bf16 = value16 (lowBF16 (Causal.masked q j)))
    : (oldForwardAddRun n (profile Bool.false rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.false (Causal.masked q j))) := by
  have groupBound := g.isLt
  have rowBound := q.isLt
  have columnBound := j.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val, inside⟩
  let z := pos.val
  have group : z / 16384 = g.val := by
    dsimp [z, pos]
    apply Nat.div_eq_of_lt_le <;> omega
  have head : z / 262144 = g.val / 16 := by
    rw [show (262144 : Nat) = 16384 * 16 by rfl, ← Nat.div_div_eq_div_mul, group]
  have headBound : g.val / 16 < 2 := by omega
  have row : z / 128 = g.val * 128 + q.val := by
    dsimp [z, pos]
    apply Nat.div_eq_of_lt_le <;> omega
  have rowIndex : (g.val * 128 + q.val) % 128 = q.val := by omega
  have column : z % 128 = j.val := by
    dsimp [z, pos]
    omega
  have source : z / 262144 % 2 * 262144 + z / 16384 % 16 * 16384 +
      z / 128 % 128 * 128 + z % 128 = g.val*16384+q.val*128+j.val := by
    rw [head, Nat.mod_eq_of_lt headBound, group, row, rowIndex, column]
    have decomposition := Nat.mod_add_div g.val 16
    omega
  have mask : z / 262144 % 2 * 16384 + z / 128 % 128 * 128 + z % 128 =
      (g.val / 16) * 16384 + q.val * 128 + j.val := by
    rw [head, Nat.mod_eq_of_lt headBound, row, rowIndex, column]
  have cell := oldForwardAdd_cell n (profile Bool.false rest) s pos
  change ( oldForwardAddRun n (profile Bool.false rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = _ at cell
  rw [source, mask, word0, word1] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (mask_add Bool.false (Causal.masked q j) rest))

theorem oldForwardAdd_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (word0 : (s.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.false Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/16)*16384+q.val*128+j.val)).read .bf16 = value16 (lowBF16 (Causal.masked q j)))
    : (oldForwardAddRun 524288 (profile Bool.false rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.false (Causal.masked q j))) :=
  oldForwardAdd_causal_cell_at 524288 rest s g q j (by have := g.isLt; have := q.isLt; have := j.isLt; omega)
    word0 word1

#axiomsClean oldForwardAdd_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
