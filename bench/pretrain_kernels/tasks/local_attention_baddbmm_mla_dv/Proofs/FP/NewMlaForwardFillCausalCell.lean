import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaFill
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile newMlaForwardFillRun

theorem newMlaForwardFill_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (word0 : (s.mem "candidate_vtriu" (q.val*128+j.val)).read .bool = Causal.masked q j)
    (word1 : (s.mem "candidate_vto_copy" (g.val*16384+q.val*128+j.val)).read .real = value32 (scoreWord Bool.true Bool.true))
    : (newMlaForwardFillRun 131072 Bool.true rest s).val.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+j.val) = Cell.mk .real (value32 (Causal.score Bool.true Bool.true q j)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin 131072 := ⟨g.val*16384+q.val*128+j.val,by omega⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = q.val*128+j.val := by omega
  have addr1 : (((((g.val*16384+q.val*128+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+q.val*128+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := newMlaForwardFill_cell 131072 Bool.true rest s pos
  change (newMlaForwardFillRun 131072 Bool.true rest s).val.mem "candidate_vmasked_fill" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0,addr1,word1] at cell
  have words := filled_candidate Bool.true rest (if q.val<j.val then 1 else 0)
  by_cases blocked : q.val<j.val
  · apply cell.trans
    simpa [Causal.score,Causal.masked,blocked,scoreAt] using congrArg (Cell.mk .real) words
  · apply cell.trans
    simpa [Causal.score,Causal.masked,blocked,scoreAt] using congrArg (Cell.mk .real) words

#axiomsClean newMlaForwardFill_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
