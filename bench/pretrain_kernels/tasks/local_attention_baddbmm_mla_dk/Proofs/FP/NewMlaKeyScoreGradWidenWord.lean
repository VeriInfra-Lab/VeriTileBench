import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.NewMlaKeyScoreGradWidenMap
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla_dk.Proofs.FP.KeyMapWords

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

attribute [local irreducible] profile newMlaKeyScoreGradWidenRun

theorem newMlaKeyScoreGradWiden_word (rest : Algebra Carrier) (s : State Carrier) (q j : Fin 128)
    (x : FP.Value .bf16) (input : (s.mem "candidate_vbmm_1" (q.val*128+j.val)).read .bf16=value16 x) :
    (newMlaKeyScoreGradWidenRun 131072 Bool.true rest s).val.mem "candidate_vto_copy_2" (q.val*128+j.val) =
      Cell.mk .real (value32 (FP.cast .fp32 .ieeeValue x)) := by
  let atOut : Fin 131072 := ⟨q.val*128+j.val,by have hq:=q.isLt; have hj:=j.isLt; omega⟩
  have cell := newMlaKeyScoreGradWiden_cell 131072 Bool.true rest s atOut
  simp only [atOut,key_batch0_address,input] at cell
  exact cell.trans (congrArg (Cell.mk .real) (exact_widenBF rest x))

#axiomsClean newMlaKeyScoreGradWiden_word
end
end VeriTile.Triton.FP.BaddbmmMask
