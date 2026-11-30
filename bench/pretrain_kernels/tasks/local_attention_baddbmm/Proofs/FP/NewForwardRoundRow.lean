import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapRound
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] newForwardRoundRun

theorem newForwardRound_row_at (n : Nat) (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (j : Fin 128)
    (inside : g.val * 16384 + j.val < n)
    (word0 : (s.mem "candidate_vsoftmax" (g.val*16384+j.val)).read .real = value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true)))
    : (newForwardRoundRun n Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+j.val) = Cell.mk .bf16 (value16 (probabilityAt Bool.true j.val)) := by
  have gh := g.isLt
  have jh := j.isLt
  let pos : Fin n := ⟨g.val*16384+j.val,inside⟩
  have addr0 : (((((g.val*16384+j.val) / 262144) % 2) * 262144) + ((((g.val*16384+j.val) / 16384) % 16) * 16384) + ((((g.val*16384+j.val) / 128) % 128) * 128) + ((g.val*16384+j.val) % 128)) = g.val*16384+j.val := by omega
  have cell := newForwardRound_cell n Bool.false rest s pos
  change (newForwardRoundRun n Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+j.val) = _ at cell
  simp only [pos,addr0,word0] at cell
  exact cell

theorem newForwardRound_row (rest : Algebra Carrier) (s : State Carrier) (g : Fin 32) (j : Fin 128)
    (word0 : (s.mem "candidate_vsoftmax" (g.val*16384+j.val)).read .real = value32 (FP.div .ieeeValue (exponentAt Bool.true j.val) (denomWord Bool.true)))
    : (newForwardRoundRun 524288 Bool.false rest s).val.mem "candidate_vto_copy_1" (g.val*16384+j.val) = Cell.mk .bf16 (value16 (probabilityAt Bool.true j.val)) :=
  newForwardRound_row_at 524288 rest s g j (by have hg := g.isLt; have hj := j.isLt; omega) word0

#axiomsClean newForwardRound_row_at
#axiomsClean newForwardRound_row

end
end VeriTile.Triton.FP.BaddbmmMask
