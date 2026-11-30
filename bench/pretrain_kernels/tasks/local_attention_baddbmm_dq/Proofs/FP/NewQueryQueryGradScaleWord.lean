import bench.pretrain_kernels.tasks.local_attention_baddbmm_dq.Proofs.FP.NewQueryQueryGradScaleMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradScalarOps

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

attribute [local irreducible] profile newQueryQueryGradScaleRun

theorem newQueryQueryGradScale_word (n i : Nat) (within : i<n) (packed : i<524288)
    (rest : Algebra Carrier) (s : State Carrier) (x : FP.Value .bf16)
    (input : (s.mem "candidate_vbmm_2" i).read .bf16=value16 x) :
    (newQueryQueryGradScaleRun n Bool.false rest s).val.mem "candidate_vmul" i =
      Cell.mk .bf16 (value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.false)))) := by
  have cell := newQueryQueryGradScale_cell n Bool.false rest s ⟨i,within⟩
  have address := regular_tile_cell_address i packed
  simp only [Fin.val_mk,address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (regular_scale_grad_word rest x))

#axiomsClean newQueryQueryGradScale_word
end
end VeriTile.Triton.FP.BaddbmmMask
