import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.OldGradientScoreGradWidenMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradScalarOps

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

attribute [local irreducible] profile oldGradientScoreGradWidenRun

theorem oldGradientScoreGradWiden_word (n i : Nat) (within : i<n) (packed : i<524288)
    (rest : Algebra Carrier) (s : State Carrier) (x : FP.Value .bf16)
    (input : (s.mem "vbmm_2" i).read .bf16=value16 x) :
    (oldGradientScoreGradWidenRun n Bool.false rest s).val.mem "vto_copy_2" i =
      Cell.mk .real (value32 (FP.cast .fp32 .ieeeValue x)) := by
  have cell := oldGradientScoreGradWiden_cell n Bool.false rest s ⟨i,within⟩
  have address := regular_dense_cell_address i packed
  simp only [Fin.val_mk,address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (regular_widen_grad_word rest x))

#axiomsClean oldGradientScoreGradWiden_word
end
end VeriTile.Triton.FP.BaddbmmMask
