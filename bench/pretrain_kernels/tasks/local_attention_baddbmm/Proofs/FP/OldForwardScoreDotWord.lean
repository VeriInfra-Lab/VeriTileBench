import bench.pretrain_kernels.tasks.local_attention_baddbmm.Proofs.FP.OldForwardScoreDotExecution
import bench.pretrain_kernels.tasks.local_attention_baddbmm_mla.Proofs.FP.ScoreProjection

namespace VeriTile.Triton.FP.BaddbmmMask
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7200000

theorem oldForwardScoreDot_word (rest : Algebra Carrier) (s : State Carrier) (group : Nat) (i : TileIndex [128,128])
    (q : ∀ x, (s.mem "input0" x).read .bf16=value16 qUniform)
    (k : ∀ x, (s.mem "input1" x).read .bf16=value16 kUniform) :
    oldForwardScoreDotMatrix Bool.false rest s group i=Cell.mk .bf16 (value16 (FP.cast .bf16 .ieeeValue (dotWord Bool.false))) := by
  let a := oldForwardScoreDotInputA s group
  let b := oldForwardScoreDotInputB s group
  rcases i with ⟨row,col,⟨⟩⟩
  have word : oracle rest 128 128 128 a b (row,col,PUnit.unit)=value32 (dotWord Bool.false) :=
    (ordered_words rest a b row col (fun _=>qUniform) (fun _=>kUniform)
      (fun _=>q _) (fun _=>k _)).trans (congrArg value32 (uniform_dot Bool.false))
  change Cell.mk .bf16 ((profile Bool.false rest).cast none .fp32 .bf16 (oracle rest 128 128 128 a b (row,col,PUnit.unit)))=_
  rw [word]
  rfl

#axiomsClean oldForwardScoreDot_word
end
end VeriTile.Triton.FP.BaddbmmMask
