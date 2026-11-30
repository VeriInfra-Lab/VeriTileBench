import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapWiden
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile newForwardWidenRun

theorem newForwardWiden_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (inside : g.val * 16384 + q.val * 128 + j.val < n)
    (word0 : (s.mem "candidate_vbaddbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.false Bool.true))
    : (newForwardWidenRun n Bool.false rest s).val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val) = Cell.mk .real (value32 (scoreWord Bool.false Bool.true)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val, inside⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 262144) % 2) * 262144) + ((((g.val*16384+q.val*128+j.val) / 16384) % 16) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := newForwardWiden_cell n Bool.false rest s pos
  change (newForwardWidenRun n Bool.false rest s).val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell.trans (congrArg (Cell.mk .real) (widened_candidate Bool.false rest))

theorem newForwardWiden_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (word0 : (s.mem "candidate_vbaddbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.false Bool.true))
    : (newForwardWidenRun 524288 Bool.false rest s).val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val) = Cell.mk .real (value32 (scoreWord Bool.false Bool.true)) :=
  newForwardWiden_causal_cell_at 524288 rest s g q j
    (by have hg := g.isLt; have hq := q.isLt; have hj := j.isLt; omega) word0

#axiomsClean newForwardWiden_causal_cell_at
#axiomsClean newForwardWiden_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
