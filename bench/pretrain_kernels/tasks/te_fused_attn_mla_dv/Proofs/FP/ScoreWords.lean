import bench.pretrain_kernels.tasks.te_fused_attn_mla_dv.Proofs.FP.Causal
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.DotWords
namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

def qkOccurrence (row key : Fin 128) : Fin 16384 :=
  ⟨row.val*128+key.val,by
    have hr:=row.isLt
    have hk:=key.isLt
    omega⟩

theorem qk_row (row key : Fin 128) : (qkOccurrence row key).val/128=row.val := by
  have hk:=key.isLt
  simp only [qkOccurrence]
  omega
theorem qk_key (row key : Fin 128) : (qkOccurrence row key).val%128=key.val := by
  have hk:=key.isLt
  simp only [qkOccurrence]
  omega

theorem block_offset (row key : Fin 128) : dotOffset 0 (row,key,PUnit.unit)=(qkOccurrence row key).val := by
  simp [dotOffset,qkOccurrence]

theorem original2_block_query (r : Fin 128) (k : Fin 192) :
    original2AddrA 0 r.val k.val % 192=k.val := by
  have hr:=r.isLt
  have hk:=k.isLt
  unfold original2AddrA
  omega
theorem candidate2_block_query (r : Fin 128) (k : Fin 192) :
    candidate2AddrA 0 r.val k.val % 192=k.val := by
  have hr:=r.isLt
  have hk:=k.isLt
  unfold candidate2AddrA
  omega

private theorem candidate2_a_bound (g : Nat) (r : Fin 128) (k : Fin 192) :
    candidate2AddrA g r.val k.val < 196608 := by
  have group := Nat.mod_lt g (by decide : 0 < 8)
  have row := r.isLt
  have lane := k.isLt
  unfold candidate2AddrA
  omega

theorem original2_row_scores (rest : Algebra Carrier) (s : State Carrier) (r j : Fin 128)
    (q : ∀ i : Nat, (s.mem "input0" i).read .bf16=value16 (queryInput i))
    (k : ∀ i, (s.mem "input1" i).read .bf16=value16 oneBF) :
    original2Matrix rest s 0 (r,j,PUnit.unit)=Cell.mk .bf16 (value16 (FP.Value.infinity .bf16 Bool.false)) := by
  let a := original2InputA s 0
  let b := original2InputB s 0
  have left (i : Fin 192) : a (r,i,PUnit.unit)=value16 (queryWord i.val) := by
    change (s.mem "input0" (original2AddrA 0 r.val i.val)).read .bf16=_
    rw [q,queryInput,original2_block_query]
  have right (i : Fin 192) : b (i,j,PUnit.unit)=value16 oneBF := k _
  have computed : dot rest .bf16 a b (r,j,PUnit.unit)=value32 largeSum :=
    (ordered_words rest a b r j (fun i=>queryWord i.val) (fun _=>oneBF) left right).trans
      (congrArg value32 query_dot_words)
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (r,j,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) old_score_word.1

theorem candidate2_row_scores (rest : Algebra Carrier) (s : State Carrier) (r j : Fin 128)
    (q : ∀ i : Fin 196608,
      (s.mem "candidate_vto_copy" i.val).read .real=value32 (FP.cast .fp32 .ieeeValue (queryInput i.val)))
    (k : ∀ i : Fin 196608,
      (s.mem "candidate_vto_copy_1" i.val).read .real=value32 (FP.cast .fp32 .ieeeValue oneBF)) :
    candidate2Matrix rest s 0 (r,j,PUnit.unit)=Cell.mk .real (value32 largeSum) := by
  let M := selected rest
  let a := candidate2InputA M s 0
  let b := candidate2InputB M s 0
  have left (i : Fin 192) : a (r,i,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (queryWord i.val)) := by
    change (s.mem "candidate_vto_copy" (candidate2AddrA 0 r.val i.val)).read .real=_
    have word := q ⟨_,candidate2_a_bound 0 r i⟩
    change (s.mem "candidate_vto_copy" (candidate2AddrA 0 r.val i.val)).read .real =
      value32 (FP.cast .fp32 .ieeeValue (queryInput (candidate2AddrA 0 r.val i.val))) at word
    rw [word,queryInput,candidate2_block_query]
  have right (i : Fin 192) : b (i,j,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue oneBF) :=
    k ⟨_,candidate2_b_bound 0 i j⟩
  have computed : dot rest .fp32 a b (r,j,PUnit.unit)=value32 largeSum :=
    (ordered_widened_words rest a b r j (fun i=>queryWord i.val) (fun _=>oneBF) left right).trans
      (congrArg value32 query_dot_words)
  change Cell.mk .real (M.cast (some .fp32) .real .real (dot rest .fp32 a b (r,j,PUnit.unit)))=_
  rw [computed]
  rfl

#axiomsClean original2_row_scores
#axiomsClean candidate2_row_scores
end
end VeriTile.Triton.FP.TEMlaPair.Forward
