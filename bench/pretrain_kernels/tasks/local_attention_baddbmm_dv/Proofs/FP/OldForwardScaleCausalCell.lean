import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapScale
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile oldForwardScaleRun

theorem oldForwardScale_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (inside : g.val * 16384 + q.val * 128 + j.val < n)
    (word0 : (s.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false)))
    : (oldForwardScaleRun n Bool.false rest s).val.mem "vmul" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (scaledBF16 Bool.false Bool.false)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val, inside⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 262144) % 2) * 262144) + ((((g.val*16384+q.val*128+j.val) / 16384) % 16) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := oldForwardScale_cell n Bool.false rest s pos
  change (oldForwardScaleRun n Bool.false rest s).val.mem "vmul" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_scale Bool.false rest))

theorem oldForwardScale_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (word0 : (s.mem "vbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false)))
    : (oldForwardScaleRun 524288 Bool.false rest s).val.mem "vmul" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (scaledBF16 Bool.false Bool.false)) :=
  oldForwardScale_causal_cell_at 524288 rest s g q j
    (by have hg := g.isLt; have hq := q.isLt; have hj := j.isLt; omega) word0

#axiomsClean oldForwardScale_causal_cell_at
#axiomsClean oldForwardScale_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
