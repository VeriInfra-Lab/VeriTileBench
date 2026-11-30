import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaMaskValue
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile oldMlaForwardMaskValueRun

theorem oldMlaForwardMaskValue_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 2) (q j : Fin 128)
    (word0 : (s.mem "vtriu" (q.val*128+j.val)).read .bool = Causal.masked q j)
    : (oldMlaForwardMaskValueRun 32768 Bool.true rest s).val.mem "vmasked_fill" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (lowBF16 (Causal.masked q j))) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin 32768 := ⟨g.val*16384+q.val*128+j.val,by omega⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = q.val*128+j.val := by omega
  have cell := oldMlaForwardMaskValue_cell 32768 Bool.true rest s pos
  change (oldMlaForwardMaskValueRun 32768 Bool.true rest s).val.mem "vmasked_fill" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  have decimal : (0.0 : ℝ) = 0 := by norm_num
  have word := exact_mask Bool.true (Causal.masked q j) rest
  simp only [decimal] at word
  exact cell.trans (congrArg (Cell.mk .bf16) word)

#axiomsClean oldMlaForwardMaskValue_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
