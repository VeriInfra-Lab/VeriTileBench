import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapRound
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] newForwardRoundRun

theorem newForwardRound_causal_cell_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (inside : g.val * 16384 + q.val * 128 + j.val < n)
    (word0 : (s.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val)).read .real = value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q))))
    : (newForwardRoundRun n Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (Causal.prob Bool.true q j)) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin n := ⟨g.val*16384+q.val*128+j.val, inside⟩
  have addr0 : (((((g.val*16384+q.val*128+j.val) / 262144) % 2) * 262144) + ((((g.val*16384+q.val*128+j.val) / 16384) % 16) * 16384) + ((((g.val*16384+q.val*128+j.val) / 128) % 128) * 128) + ((g.val*16384+q.val*128+j.val) % 128)) = g.val*16384+q.val*128+j.val := by omega
  have cell := newForwardRound_cell n Bool.false rest s pos
  change (newForwardRoundRun n Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell

theorem newForwardRound_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (q j : Fin 128)
    (word0 : (s.mem "candidate_vsoftmax" (g.val*16384+q.val*128+j.val)).read .real = value32 (FP.div .ieeeValue (Causal.exponent Bool.true q j) (Causal.countWord (Causal.count Bool.true q))))
    : (newForwardRoundRun 524288 Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+q.val*128+j.val) = Cell.mk .bf16 (value16 (Causal.prob Bool.true q j)) :=
  newForwardRound_causal_cell_at 524288 rest s g q j
    (by have hg := g.isLt; have hq := q.isLt; have hj := j.isLt; omega) word0

#axiomsClean newForwardRound_causal_cell_at
#axiomsClean newForwardRound_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
