import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaAdd
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] oldMlaForwardAddRun

theorem oldMlaForwardAdd_row_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (inside : g.val * 16384 + j.val < n)
    (word0 : (s.mem "vmul" (g.val*16384+j.val)).read .bf16 = value16 (scaledBF16 Bool.true Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/4)*16384+j.val)).read .bf16 = value16 (lowBF16 (decide (j.val ≠ 0))))
    : (oldMlaForwardAddRun n (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.true (decide (j.val ≠ 0)))) := by
  have gh := g.isLt
  have jh := j.isLt
  let pos : Fin n := ⟨g.val*16384+j.val, inside⟩
  have addr0 : (((((g.val*16384+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+j.val) / 128) % 128) * 128) + ((g.val*16384+j.val) % 128)) = g.val*16384+j.val := by omega
  have groupDiv : (g.val * 16384 + j.val) / 16384 = g.val := by
    apply Nat.div_eq_of_lt_le <;> omega
  have groupSplit : (g.val * 16384 + j.val) / 65536 = g.val / 4 := by
    rw [show (65536 : Nat) = 16384 * 4 by rfl, ← Nat.div_div_eq_div_mul, groupDiv]
  have insideHead : g.val / 4 < 2 := by omega
  have row : (g.val * 16384 + j.val) / 128 = g.val * 128 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have col : (g.val * 16384 + j.val) % 128 = j.val := by omega
  have addr1 : (((((g.val*16384+j.val) / 65536) % 2) * 16384) + ((((g.val*16384+j.val) / 128) % 128) * 128) + ((g.val*16384+j.val) % 128)) = (g.val/4)*16384+j.val := by
    rw [groupSplit, Nat.mod_eq_of_lt insideHead, row, col]
    simp
  have cell := oldMlaForwardAdd_cell n (profile Bool.true rest) s pos
  change (oldMlaForwardAddRun n (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+j.val) = _ at cell
  simp only [pos,addr0,word0,addr1,word1] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (mask_add Bool.true (decide (j.val ≠ 0)) rest))

theorem oldMlaForwardAdd_row (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (word0 : (s.mem "vmul" (g.val*16384+j.val)).read .bf16 = value16 (scaledBF16 Bool.true Bool.false))
    (word1 : (s.mem "vmasked_fill" ((g.val/4)*16384+j.val)).read .bf16 = value16 (lowBF16 (decide (j.val ≠ 0))))
    : (oldMlaForwardAddRun 131072 (profile Bool.true rest) s).val.mem "vadd" (g.val*16384+j.val) = Cell.mk .bf16 (value16 (originalBF Bool.true (decide (j.val ≠ 0)))) :=
  oldMlaForwardAdd_row_at 131072 rest s g j (by have := g.isLt; have := j.isLt; omega) word0 word1

#axiomsClean oldMlaForwardAdd_row

end
end VeriTile.Triton.FP.BaddbmmMask
