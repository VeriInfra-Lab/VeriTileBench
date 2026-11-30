import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.Original12Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dk.Proofs.FP.Candidate12Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientUpstream
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17000000

private theorem nan_right_dot (a : Fin 128→FP.Value .bf16) :
    wordDot 128 a (fun _=>nan16)=nan32 := by
  have product (j : Fin 128) :
      FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a j)) nan32=nan32 := by
    rw [FP.ScalarOpsLaws.mul_comm]
    exact mul_nan _
  simp only [wordDot,widen_nan,product]
  exact old_row_total

private theorem query_zero_dot (address : Fin 128→Nat) :
    wordDot 128 (fun i=>queryInput (address i)) (fun _=>zero16)=zero32 := by
  simp only [wordDot,widen_zero,queryInput,finite_q_zero]
  apply fold_fixed
  intro k seen
  exact zero_add_zero

private theorem keyOriginal12_grad_addr (i : Fin 128) :
    keyOriginal12AddrB 0 i.val 0<16384 := by
  have h:=i.isLt
  unfold keyOriginal12AddrB
  omega

private theorem keyCandidate12_grad_addr (i : Fin 128) :
    keyCandidate12AddrB 0 i.val 0<16384 := by
  have h:=i.isLt
  unfold keyCandidate12AddrB
  omega

theorem keyOriginal12_first (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem "vmul_1" j.val).read .bf16=value16 nan16)
    (inputs : GradientInputs s) :
    keyOriginal12Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 nan16) := by
  let a := keyOriginal12InputA s 0
  let b := keyOriginal12InputB s 0
  have grad (i : Fin 128) : b (i,0,PUnit.unit)=value16 nan16 :=
    scores ⟨_,keyOriginal12_grad_addr i⟩
  have value (i : Fin 128) : a (0,i,PUnit.unit)=value16 (queryInput (keyOriginal12AddrA 0 0 i.val)) :=
    inputs.q _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 nan32 :=
    (ordered_words rest a b 0 0 (fun i=>queryInput (keyOriginal12AddrA 0 0 i.val)) (fun _=>nan16) value grad).trans
      (congrArg value32 (nan_right_dot _))
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_nan

theorem keyCandidate12_first (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem "candidate_vmul_1" j.val).read .real=value32 zero32)
    (widened : GradientWidened s) :
    keyCandidate12Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .real (value32 zero32) := by
  let M := selected rest
  let a := keyCandidate12InputA M s 0
  let b := keyCandidate12InputB M s 0
  have grad (i : Fin 128) : b (i,0,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue zero16) := by
    rw [widen_zero]
    exact scores ⟨_,keyCandidate12_grad_addr i⟩
  have value (i : Fin 128) : a (0,i,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (queryInput (keyCandidate12AddrA 0 0 i.val))) :=
    widened.q ⟨_,keyCandidate12_a_bound 0 0 i⟩
  have computed : dot rest .fp32 a b (0,0,PUnit.unit)=value32 zero32 :=
    (ordered_widened_words rest a b 0 0 (fun i=>queryInput (keyCandidate12AddrA 0 0 i.val)) (fun _=>zero16) value grad).trans
      (congrArg value32 (query_zero_dot _))
  change Cell.mk .real (M.cast (some .fp32) .real .real (dot rest .fp32 a b (0,0,PUnit.unit)))=_
  rw [computed]
  rfl

#axiomsClean keyOriginal12_first
#axiomsClean keyCandidate12_first
end
end VeriTile.Triton.FP.TEMlaPair.Forward
