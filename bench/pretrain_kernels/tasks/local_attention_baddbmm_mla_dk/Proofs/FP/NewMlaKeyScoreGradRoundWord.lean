import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradRoundMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyMapWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

attribute [local irreducible] profile newMlaKeyScoreGradRoundRun

theorem newMlaKeyScoreGradRound_word (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128)
    (x : FP.Value .fp32) (input : (s.mem "candidate_vmasked_fill_1" (q.val*128+j.val)).read .real=value32 x) :
    (newMlaKeyScoreGradRoundRun 131072 Bool.true rest s).val.mem "candidate_vto_copy_3" (q.val*128+j.val) =
      Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue x)) := by
  let atOut : Fin 131072 := ⟨q.val*128+j.val,by have hq:=q.isLt; have hj:=j.isLt; omega⟩
  have cell := newMlaKeyScoreGradRound_cell 131072 Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .bf16) (exact_narrowBF rest x))

#axiomsClean newMlaKeyScoreGradRound_word
end
end VeriTile.Triton.FP.BaddbmmMask
