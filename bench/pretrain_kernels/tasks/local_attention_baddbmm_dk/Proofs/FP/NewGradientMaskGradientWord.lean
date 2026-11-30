import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientMaskGradientMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradScalarOps

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

attribute [local irreducible] profile newGradientMaskGradientRun

theorem newGradientMaskGradient_word (n i : Nat) (within : i<n) (packed : i<524288)
    (rest : Algebra Carrier) (s : State Carrier)
    (input : (s.mem "candidate_vsoftmax_backward_data" i).read .real=value32 zero32) :
    (newGradientMaskGradientRun n Bool.false rest s).val.mem "candidate_vmasked_fill_1" i =
      Cell.mk .real (value32 zero32) := by
  have cell := newGradientMaskGradient_cell n Bool.false rest s ⟨i,within⟩
  have address := regular_dense_cell_address i packed
  simp only [Fin.val_mk,address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (regular_mask_grad_word rest _))

#axiomsClean newGradientMaskGradient_word
end
end VeriTile.Triton.FP.BaddbmmMask
