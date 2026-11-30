import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.MapMask
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.CausalWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7400000

attribute [local irreducible] profile newForwardMaskRun

theorem newForwardMask_causal_cell (rest : Algebra Carrier) (s : State Carrier) (g : Fin 1) (q j : Fin 128)
    : (newForwardMaskRun 16384 Bool.false rest s).val.mem "candidate_vtriu" (g.val*16384+q.val*128+j.val) = Cell.mk .bool (Causal.masked q j) := by
  have gh := g.isLt
  have jh := j.isLt
  have qh := q.isLt
  let pos : Fin 16384 := ⟨g.val*16384+q.val*128+j.val,by omega⟩
  have cell := newForwardMask_cell 16384 Bool.false rest s pos
  change (newForwardMaskRun 16384 Bool.false rest s).val.mem "candidate_vtriu" (g.val*16384+q.val*128+j.val) = _ at cell
  have word : ((g.val*16384+q.val*128+j.val)%128 ≥ (((g.val*16384+q.val*128+j.val)/128)%128)+1) ↔ q.val<j.val := by omega
  simpa only [pos,word,Causal.masked] using cell

#axiomsClean newForwardMask_causal_cell

end
end VeriTile.Triton.FP.BaddbmmMask
