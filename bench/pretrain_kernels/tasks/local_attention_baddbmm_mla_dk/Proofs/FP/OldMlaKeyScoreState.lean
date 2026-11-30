import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyBounds
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardScaleCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardAddCausalCell
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dv.Proofs.FP.OldMlaForwardWidenCausalCell

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
  (Carrier value16 value32)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

attribute [local irreducible] profile ComputeKernel.surfaceBody oldMlaForwardScaleRun oldMlaForwardAddRun oldMlaForwardWidenRun

def scores (s : State Carrier) : Prop :=
  ∀ (g : Fin 8) (q j : Fin 128), (s.mem "vto_copy" (g.val*16384+q.val*128+j.val)).read .real =
    value32 (Causal.score Bool.true Bool.false q j)

def scoreTail : List ComputeStmt :=
  oldMlaForwardScale.surfaceBody ++
    (oldMlaForwardAdd.surfaceBody ++ oldMlaForwardWiden.surfaceBody)

def score_scale_state (rest : Algebra Carrier) (dot : State Carrier) : State Carrier :=
  (oldMlaForwardScaleRun 131072 Bool.true rest dot).val

def score_add_state (rest : Algebra Carrier) (dot : State Carrier) : State Carrier :=
  (oldMlaForwardAddRun 131072 (profile Bool.true rest) (score_scale_state rest dot)).val

def score_state (rest : Algebra Carrier) (dot : State Carrier) : State Carrier :=
  (oldMlaForwardWidenRun 131072 Bool.true rest (score_add_state rest dot)).val

end
end VeriTile.Triton.FP.BaddbmmMask
