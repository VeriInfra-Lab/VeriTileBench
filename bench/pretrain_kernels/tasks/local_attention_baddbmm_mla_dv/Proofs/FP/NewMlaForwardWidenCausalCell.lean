import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaWiden
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile newMlaForwardWidenRun

theorem newMlaForwardWiden_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (word0 : (s.mem "candidate_vbaddbmm" (g.val*16384+q.val*128+j.val)).read .bf16 = value16 (scaledBF16 Bool.true Bool.true))
    : (newMlaForwardWidenRun 131072 Bool.true rest s).val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val) = Cell.mk .real (value32 (scoreWord Bool.true Bool.true)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin 131072 := ⟨g.val*16384+q.val*128+j.val,by omega⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+q.val*128+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := newMlaForwardWiden_cell 131072 Bool.true rest s pos
  change (newMlaForwardWidenRun 131072 Bool.true rest s).val.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell.trans (congrArg (Cell.mk .real) (widened_candidate Bool.true rest))

#axiomsClean newMlaForwardWiden_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
