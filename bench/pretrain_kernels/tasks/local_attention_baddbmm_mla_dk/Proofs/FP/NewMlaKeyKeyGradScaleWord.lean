import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyKeyGradScaleMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyMapWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

attribute [local irreducible] profile newMlaKeyKeyGradScaleRun

theorem newMlaKeyKeyGradScale_word_at (n : Nat) (positive : 0 < n) (rest : Algebra Carrier) (s : State Carrier)
    (x : FP.Value .bf16) (input : (s.mem "candidate_vbmm_2" (0)).read .bf16=value16 x) :
    (newMlaKeyKeyGradScaleRun n Bool.true rest s).val.mem "candidate_vmul" (0) =
      Cell.mk .bf16 (value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.true)))) := by
  let first : Fin n := ⟨0, positive⟩
  have cell := newMlaKeyKeyGradScale_cell n Bool.true rest s first
  simp only [first, Fin.val_mk,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_keyScale rest x))

theorem newMlaKeyKeyGradScale_word (rest : Algebra Carrier) (s : State Carrier)
    (x : FP.Value .bf16) (input : (s.mem "candidate_vbmm_2" (0)).read .bf16=value16 x) :
    (newMlaKeyKeyGradScaleRun 196608 Bool.true rest s).val.mem "candidate_vmul" (0) =
      Cell.mk .bf16 (value16 (FP.mul .ieeeValue x (FP.cast .bf16 .ieeeValue (scaleWord Bool.true)))) :=
  newMlaKeyKeyGradScale_word_at 196608 (by decide) rest s x input

#axiomsClean newMlaKeyKeyGradScale_word
end
end VeriTile.Triton.FP.BaddbmmMask
