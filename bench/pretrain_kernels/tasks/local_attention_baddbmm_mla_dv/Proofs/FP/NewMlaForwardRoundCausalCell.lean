import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaRound
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] newMlaForwardRoundRun

theorem newMlaForwardRound_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (q j : Fin 128)
    (word0 : (s.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val)).read .real = value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q))))
    : (newMlaForwardRoundRun 131072 Bool.true rest s).val.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (Causal.prob Bool.true q j)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin 131072 := ⟨g.val*16384+q.val*128+j.val,by omega⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+q.val*128+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := newMlaForwardRound_cell 131072 Bool.true rest s pos
  change (newMlaForwardRoundRun 131072 Bool.true rest s).val.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell

#axiomsClean newMlaForwardRound_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
