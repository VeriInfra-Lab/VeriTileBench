import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaFill
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] newMlaForwardFillRun

theorem newMlaForwardFill_row (rest : Algebra Carrier) (s : State Carrier) (g : Fin 8) (j : Fin 128)
    (word0 : (s.mem "candidate_vtriu" (j.val)).read .bool = decide (j.val ≠ 0))
    (word1 : (s.mem "candidate_vto_copy" (g.val*16384+j.val)).read .real = value32 (scoreWord Bool.true Bool.true))
    : (newMlaForwardFillRun 131072 Bool.true rest s).val.mem "candidate_vmasked_fill" (g.val*16384+j.val) = Cell.mk .real (value32 (scoreAt Bool.true Bool.true j.val)) := by
  have gh := g.isLt
  have jh := j.isLt
  let pos : Fin 131072 := ⟨g.val*16384+j.val,by omega⟩
  have addr0 : (((((g.val*16384+j.val) / 128) % 128) * 128) + ((g.val*16384+j.val) % 128)) = j.val := by omega
  have addr1 : (((((g.val*16384+j.val) / 65536) % 2) * 65536) + ((((g.val*16384+j.val) / 16384) % 4) * 16384) + ((((g.val*16384+j.val) / 128) % 128) * 128) + ((g.val*16384+j.val) % 128)) = g.val*16384+j.val := by omega
  have cell := newMlaForwardFill_cell 131072 Bool.true rest s pos
  change (newMlaForwardFillRun 131072 Bool.true rest s).val.mem "candidate_vmasked_fill" (g.val*16384+j.val) = _ at cell
  simp only [pos,addr0,word0,addr1,word1] at cell
  exact cell.trans (congrArg (Cell.mk .real) (filled_candidate Bool.true rest j.val))

#axiomsClean newMlaForwardFill_row

end
end VeriTile.Triton.FP.BaddbmmMask
