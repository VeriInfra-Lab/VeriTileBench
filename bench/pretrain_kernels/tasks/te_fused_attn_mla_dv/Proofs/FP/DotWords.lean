import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Softmax
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueOriginal8Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ValueCandidate8Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.ScoreWords
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

def stagedProbability (candidate : Bool) (row key : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (blockProbability candidate row key)

private theorem zero_tail_dot :
    wordDot 128 (fun j=>stagedProbability Bool.true j.val 0) (fun _=>zero16)=zero32 := by
  unfold wordDot
  simp only [widen_zero]
  apply fold_fixed
  intro j seen
  change FP.add .ieeeValue zero32
    (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (causalProbability j.val 0))) zero32)=_
  rw [causal_probability_zero,zero_add_zero]

private theorem nan_tail_dot :
    wordDot 128 (fun j=>stagedProbability Bool.false j.val 0) (fun _=>zero16)=nan32 := by
  have same (j : Fin 128) : stagedProbability Bool.false j.val 0=nan16 := narrow_nan
  simp only [wordDot,same,widen_nan,widen_zero,mul_nan]
  exact old_row_total

private theorem value_original_decode_row (j : Fin 128) :
    valueOriginal8AddrA 0 0 j.val=(qkOccurrence j 0).val := by
  have h:=j.isLt
  simp only [valueOriginal8AddrA,qkOccurrence,Fin.val_zero]
  omega

private theorem value_candidate_decode_row (j : Fin 128) :
    valueCandidate8AddrA 0 0 j.val=(qkOccurrence j 0).val := by
  have h:=j.isLt
  simp only [valueCandidate8AddrA,qkOccurrence,Fin.val_zero]
  omega

theorem value_original_first_word (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ j : Fin 16384, (s.mem "vto_copy_1" j.val).read .bf16=
      value16 (stagedProbability Bool.false (j.val/128) (j.val%128)))
    (input : ∀ i, (s.mem "input2" i).read .bf16=value16 zero16) :
    valueOriginal8Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 nan16) := by
  let a := valueOriginal8InputA s 0
  let b := valueOriginal8InputB s 0
  have left (i : Fin 128) : a (0,i,PUnit.unit)=value16 (stagedProbability Bool.false i.val 0) := by
    change (s.mem "vto_copy_1" (valueOriginal8AddrA 0 0 i.val)).read .bf16=_
    rw [value_original_decode_row]
    have h:=probs (qkOccurrence i 0)
    rwa [qk_row,qk_key] at h
  have right (i : Fin 128) : b (i,0,PUnit.unit)=value16 zero16 := input _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 nan32 :=
    (ordered_words rest a b 0 0 (fun i=>stagedProbability Bool.false i.val 0) (fun _=>zero16) left right).trans
      (congrArg value32 nan_tail_dot)
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_nan

theorem value_candidate_first_word (rest : Algebra Carrier) (s : State Carrier)
    (probs : ∀ j : Fin 16384, (s.mem "candidate_vto_copy_2" j.val).read .bf16=
      value16 (stagedProbability Bool.true (j.val/128) (j.val%128)))
    (input : ∀ i, (s.mem "input2" i).read .bf16=value16 zero16) :
    valueCandidate8Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 zero16) := by
  let a := valueCandidate8InputA s 0
  let b := valueCandidate8InputB s 0
  have left (i : Fin 128) : a (0,i,PUnit.unit)=value16 (stagedProbability Bool.true i.val 0) := by
    change (s.mem "candidate_vto_copy_2" (valueCandidate8AddrA 0 0 i.val)).read .bf16=_
    rw [value_candidate_decode_row]
    have h:=probs (qkOccurrence i 0)
    rwa [qk_row,qk_key] at h
  have right (i : Fin 128) : b (i,0,PUnit.unit)=value16 zero16 := input _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 zero32 :=
    (ordered_words rest a b 0 0 (fun i=>stagedProbability Bool.true i.val 0) (fun _=>zero16) left right).trans
      (congrArg value32 zero_tail_dot)
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_zero

#axiomsClean value_original_first_word
#axiomsClean value_candidate_first_word
end
end VeriTile.Triton.FP.TEMlaPair.Forward
