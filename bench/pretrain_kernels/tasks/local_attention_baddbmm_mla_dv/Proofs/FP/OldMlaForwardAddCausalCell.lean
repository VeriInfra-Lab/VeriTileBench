import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaAdd
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] oldMlaForwardAddRun

theorem oldMlaForwardAdd_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (inside : g.val*16384+q.val*128+j.val < n)
    (word0 : (s.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.true Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/4)*16384+q.val*128+j.val)).read .bf16 = value16 (lowBF16 (Causal.masked q j)))
    : (oldMlaForwardAddRun n (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.true (Causal.masked q j))) := by
  have groupBound := g.isLt
  have rowBound := q.isLt
  have columnBound := j.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val, inside⟩
  let z := pos.val
  have group : z / 16384 = g.val := by
    dsimp [z, pos]
    apply Nat.div_eq_of_lt_le <;> omega
  have head : z / 65536 = g.val / 4 := by
    rw [show (65536 : Nat) = 16384 * 4 by rfl, ← Nat.div_div_eq_div_mul, group]
  have headBound : g.val / 4 < 2 := by omega
  have row : z / 128 = g.val * 128 + q.val := by
    dsimp [z, pos]
    apply Nat.div_eq_of_lt_le <;> omega
  have rowIndex : (g.val * 128 + q.val) % 128 = q.val := by omega
  have column : z % 128 = j.val := by
    dsimp [z, pos]
    omega
  have source : z / 65536 % 2 * 65536 + z / 16384 % 4 * 16384 +
      z / 128 % 128 * 128 + z % 128 = g.val*16384+q.val*128+j.val := by
    rw [head, Nat.mod_eq_of_lt headBound, group, row, rowIndex, column]
    have decomposition := Nat.mod_add_div g.val 4
    omega
  have mask : z / 65536 % 2 * 16384 + z / 128 % 128 * 128 + z % 128 =
      (g.val / 4) * 16384 + q.val * 128 + j.val := by
    rw [head, Nat.mod_eq_of_lt headBound, row, rowIndex, column]
  have cell := oldMlaForwardAdd_cell n (profile Bool.true rest) s pos
  change ( oldMlaForwardAddRun n (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = _ at cell
  rw [source, mask, word0, word1] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (mask_add Bool.true (Causal.masked q j) rest))

theorem oldMlaForwardAdd_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (word0 : (s.mem "vmul" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.true Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/4)*16384+q.val*128+j.val)).read .bf16 = value16 (lowBF16 (Causal.masked q j)))
    : (oldMlaForwardAddRun 131072 (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.true (Causal.masked q j))) :=
  oldMlaForwardAdd_causal_cell_at 131072 rest s g q j (by have := g.isLt; have := q.isLt; have := j.isLt; omega)
    word0 word1

#axiomsClean oldMlaForwardAdd_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
