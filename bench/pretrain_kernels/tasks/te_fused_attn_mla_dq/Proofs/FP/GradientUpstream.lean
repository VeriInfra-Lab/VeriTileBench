import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientOriginal7Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientCandidate7Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientInputs
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.BlockLayout
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 17000000

theorem zero_one_dot (n : Nat) :
    wordDot n (fun _=>zero16) (fun _=>one16)=zero32 := by
  simp only [wordDot,widen_zero,widen_one,product_zero_one]
  apply fold_fixed
  intro k seen
  exact zero_add_zero

theorem gradient_original_matrix (rest : Algebra Carrier) (s : State Carrier) (row col : Fin 128)
    (inputs : GradientInputs s) :
    gradientOriginal7Matrix rest s 0 (row,col,PUnit.unit)=Cell.mk .bf16 (value16 zero16) := by
  let a := gradientOriginal7InputA s 0
  let b := gradientOriginal7InputB s 0
  have left (j : Fin 128) : a (row,j,PUnit.unit)=value16 zero16 := inputs.upstream _
  have right (j : Fin 128) : b (j,col,PUnit.unit)=value16 one16 := inputs.v _
  have words : dot rest .bf16 a b (row,col,PUnit.unit)=value32 zero32 :=
    (ordered_words rest a b row col (fun _=>zero16) (fun _=>one16) left right).trans
      (congrArg value32 (zero_one_dot 128))
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (row,col,PUnit.unit)))=_
  rw [words]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_zero

theorem gradient_candidate_matrix (rest : Algebra Carrier) (s : State Carrier) (row col : Fin 128)
    (inputs : GradientInputs s) :
    gradientCandidate7Matrix rest s 0 (row,col,PUnit.unit)=Cell.mk .bf16 (value16 zero16) := by
  let a := gradientCandidate7InputA s 0
  let b := gradientCandidate7InputB s 0
  have left (j : Fin 128) : a (row,j,PUnit.unit)=value16 zero16 := inputs.upstream _
  have right (j : Fin 128) : b (j,col,PUnit.unit)=value16 one16 := inputs.v _
  have words : dot rest .bf16 a b (row,col,PUnit.unit)=value32 zero32 :=
    (ordered_words rest a b row col (fun _=>zero16) (fun _=>one16) left right).trans
      (congrArg value32 (zero_one_dot 128))
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (row,col,PUnit.unit)))=_
  rw [words]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_zero

theorem gradient_dot_block_address (j : Fin 16384) :
    TiledDot.offset [128,128] 0 (blockRow j,blockKey j,PUnit.unit)=j.val := by
  rw [gradientOriginal7_offset]
  have hj:=j.isLt
  simp only [blockRow,blockKey]
  omega

#axiomsClean gradient_original_matrix
#axiomsClean gradient_candidate_matrix
end
end VeriTile.Triton.FP.TEMlaPair.Forward
