import bench.pretrain_kernels.tasks.local_mlp_dx.Proofs.FP.Transfer

namespace VeriTile.Triton.FP.MLPBackwardDX
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem cast_dot_observation (rest : Algebra Carrier) (c : Cell Carrier)
    (computed : Carrier) (w : FP.Value .fp32)
    (store : c=Cell.mk .bf16 ((profile (witnessRest rest)).cast none .fp32 .bf16 computed))
    (arithmetic : computed=value32 w) :
    c=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue w)) := by
  rw [store,arithmetic]
  rfl

theorem final_offset (j : Fin 524288) (w : j.val=1) :
    (j.val/262144)%2*262144+(j.val/2048)%128*2048+j.val%2048=1 := by
  rw [w]

#axiomsClean cast_dot_observation
#axiomsClean final_offset

end
end VeriTile.Triton.FP.MLPBackwardDX
