import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.Original12Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.Candidate12Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientWords
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dq.Proofs.FP.GradientUpstream
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 17000000

private theorem queryOriginal12_grad_addr (i : Fin 128) :
    queryOriginal12AddrA 0 0 i.val<16384 := by
  have h:=i.isLt
  unfold queryOriginal12AddrA
  omega

private theorem queryCandidate12_grad_addr (i : Fin 128) :
    queryCandidate12AddrA 0 0 i.val<16384 := by
  have h:=i.isLt
  unfold queryCandidate12AddrA
  omega

theorem queryOriginal12_first (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem "vmul_1" j.val).read .bf16=value16 nan16)
    (inputs : GradientInputs s) :
    queryOriginal12Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 nan16) := by
  let a := queryOriginal12InputA s 0
  let b := queryOriginal12InputB s 0
  have grad (i : Fin 128) : a (0,i,PUnit.unit)=value16 nan16 :=
    scores ⟨_,queryOriginal12_grad_addr i⟩
  have value (i : Fin 128) : b (i,0,PUnit.unit)=value16 one16 :=
    inputs.k _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 nan32 :=
    (ordered_words rest a b 0 0 (fun _=>nan16) (fun _=>one16) grad value).trans
      (congrArg value32 (old_output_dot))
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_nan

theorem queryCandidate12_first (rest : Algebra Carrier) (s : State Carrier)
    (scores : ∀ j : Fin 16384, (s.mem "candidate_vmul_1" j.val).read .real=value32 zero32)
    (widened : GradientWidened s) :
    queryCandidate12Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .real (value32 zero32) := by
  let M := selected rest
  let a := queryCandidate12InputA M s 0
  let b := queryCandidate12InputB M s 0
  have grad (i : Fin 128) : a (0,i,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue zero16) := by
    rw [widen_zero]
    exact scores ⟨_,queryCandidate12_grad_addr i⟩
  have value (i : Fin 128) : b (i,0,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue one16) :=
    widened.k ⟨_,queryCandidate12_b_bound 0 i 0⟩
  have computed : dot rest .fp32 a b (0,0,PUnit.unit)=value32 zero32 :=
    (ordered_widened_words rest a b 0 0 (fun _=>zero16) (fun _=>one16) grad value).trans
      (congrArg value32 (zero_one_dot 128))
  change Cell.mk .real (M.cast (some .fp32) .real .real (dot rest .fp32 a b (0,0,PUnit.unit)))=_
  rw [computed]
  rfl

#axiomsClean queryOriginal12_first
#axiomsClean queryCandidate12_first
end
end VeriTile.Triton.FP.TEMlaPair.Forward
