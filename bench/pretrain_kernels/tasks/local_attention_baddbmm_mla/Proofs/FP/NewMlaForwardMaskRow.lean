import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.MapMlaMask
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] newMlaForwardMaskRun

theorem newMlaForwardMask_row (rest : Algebra Carrier) (s : State Carrier) (g : Fin 1) (j : Fin 128)
    : (newMlaForwardMaskRun 16384 Bool.true rest s).val.mem "candidate_vtriu" (g.val*16384+j.val) = Cell.mk .bool (decide (j.val ≠ 0)) := by
  have gh := g.isLt
  have jh := j.isLt
  let pos : Fin 16384 := ⟨g.val*16384+j.val,by omega⟩
  have cell := newMlaForwardMask_cell 16384 Bool.true rest s pos
  change (newMlaForwardMaskRun 16384 Bool.true rest s).val.mem "candidate_vtriu" (g.val*16384+j.val) = _ at cell
  have word : ((g.val*16384+j.val)%128 ≥ (((g.val*16384+j.val)/128)%128)+1) ↔ j.val ≠ 0 := by omega
  simpa only [pos,word] using cell

#axiomsClean newMlaForwardMask_row

end
end VeriTile.Triton.FP.BaddbmmMask
