import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.NewGradientScoreGradRoundMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_dk.Proofs.FP.RegularGradScalarOps

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

attribute [local irreducible] profile newGradientScoreGradRoundRun

theorem newGradientScoreGradRound_word (n i : Nat) (within : i<n) (packed : i<524288)
    (rest : Algebra Carrier) (s : State Carrier) (x : FP.Value .fp32)
    (input : (s.mem "candidate_vmasked_fill_1" i).read .real=value32 x) :
    (newGradientScoreGradRoundRun n Bool.false rest s).val.mem "candidate_vto_copy_3" i =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue x)) := by
  have cell := newGradientScoreGradRound_cell n Bool.false rest s ⟨i,within⟩
  have address := regular_dense_cell_address i packed
  simp only [Fin.val_mk,address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (regular_round_grad_word rest x))

#axiomsClean newGradientScoreGradRound_word
end
end VeriTile.Triton.FP.BaddbmmMask
