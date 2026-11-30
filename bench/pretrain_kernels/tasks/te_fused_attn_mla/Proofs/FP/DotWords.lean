import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Words
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Row
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Original2Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Candidate2Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Original8Execution
import bench.pretrain_kernels.tasks.te_fused_attn_mla.Proofs.FP.Candidate8Execution
import bench.bug_detection.tasks.ben_mask_add_vs_fill.Proofs.FP.DotWords

namespace VeriTile.Triton.FP.TEMlaPair.Forward
open VeriTile Triton FP.Structural FP.BaddbmmMask
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 12500000

private theorem accumulates_widened (rest : Algebra Carrier) {n : Nat} (ks : List (Fin n))
    (a b : Fin n→FP.Value .bf16) (seed : FP.Value .fp32) :
    ks.foldl (fun acc k=>(dotScalar rest).binary (some .fp32) .fp32 .add acc
      ((dotScalar rest).binary (some .fp32) .fp32 .mul
        (value32 (FP.cast .fp32 .ieeeValue (a k)))
        (value32 (FP.cast .fp32 .ieeeValue (b k))))) (value32 seed)=
      value32 (ks.foldl (fun acc k=>FP.add .ieeeValue acc
        (FP.mul .ieeeValue (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) seed) := by
  induction ks generalizing seed with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have step : (dotScalar rest).binary (some .fp32) .fp32 .add (value32 seed)
        ((dotScalar rest).binary (some .fp32) .fp32 .mul
          (value32 (FP.cast .fp32 .ieeeValue (a k))) (value32 (FP.cast .fp32 .ieeeValue (b k))))=
        value32 (FP.add .ieeeValue seed (FP.mul .ieeeValue
          (FP.cast .fp32 .ieeeValue (a k)) (FP.cast .fp32 .ieeeValue (b k)))) := rfl
    rw [step]
    exact ih _

theorem ordered_widened_words (rest : Algebra Carrier) {m k n : Nat}
    (a : Values Carrier .real [m,k]) (b : Values Carrier .real [k,n])
    (row : Fin m) (col : Fin n) (q w : Fin k → FP.Value .bf16)
    (left : ∀ j,a (row,j,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (q j)))
    (right : ∀ j,b (j,col,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (w j))) :
    dot rest .fp32 a b (row,col,PUnit.unit)=value32 (wordDot k q w) := by
  simp only [dot,VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.values,
    toFloat,left,right]
  rw [dotScalar_zero]
  exact accumulates_widened rest _ q w _

theorem original2_first_query (k : Fin 192) : original2AddrA 0 0 k.val=k.val := by
  have hk:=k.isLt
  unfold original2AddrA
  omega
theorem candidate2_first_query (k : Fin 192) : candidate2AddrA 0 0 k.val=k.val := by
  have hk:=k.isLt
  unfold candidate2AddrA
  omega

theorem original2_first_scores (rest : Algebra Carrier) (s : State Carrier) (j : Fin 128)
    (q : ∀ i : Fin 192, (s.mem "input0" i.val).read .bf16=value16 (queryWord i.val))
    (k : ∀ i, (s.mem "input1" i).read .bf16=value16 oneBF) :
    original2Matrix rest s 0 (0,j,PUnit.unit)=Cell.mk .bf16 (value16 (FP.Value.infinity .bf16 Bool.false)) := by
  let a := original2InputA s 0
  let b := original2InputB s 0
  have left (i : Fin 192) : a (0,i,PUnit.unit)=value16 (queryWord i.val) := by
    change (s.mem "input0" (original2AddrA 0 0 i.val)).read .bf16=_
    rw [original2_first_query]
    exact q i
  have right (i : Fin 192) : b (i,j,PUnit.unit)=value16 oneBF := k _
  have computed : dot rest .bf16 a b (0,j,PUnit.unit)=value32 largeSum :=
    (ordered_words rest a b 0 j (fun i=>queryWord i.val) (fun _=>oneBF) left right).trans
      (congrArg value32 query_dot_words)
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,j,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) old_score_word.1

theorem candidate2_first_scores (rest : Algebra Carrier) (s : State Carrier) (j : Fin 128)
    (q : ∀ i : Fin 192,
      (s.mem "candidate_vto_copy" i.val).read .real=value32 (FP.cast .fp32 .ieeeValue (queryWord i.val)))
    (k : ∀ i : Fin 196608,
      (s.mem "candidate_vto_copy_1" i.val).read .real=value32 (FP.cast .fp32 .ieeeValue oneBF)) :
    candidate2Matrix rest s 0 (0,j,PUnit.unit)=Cell.mk .real (value32 largeSum) := by
  let M := selected rest
  let a := candidate2InputA M s 0
  let b := candidate2InputB M s 0
  have left (i : Fin 192) : a (0,i,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue (queryWord i.val)) := by
    change (s.mem "candidate_vto_copy" (candidate2AddrA 0 0 i.val)).read .real=_
    rw [candidate2_first_query]
    exact q i
  have right (i : Fin 192) : b (i,j,PUnit.unit)=value32 (FP.cast .fp32 .ieeeValue oneBF) :=
    k ⟨_,candidate2_b_bound 0 i j⟩
  have computed : dot rest .fp32 a b (0,j,PUnit.unit)=value32 largeSum :=
    (ordered_widened_words rest a b 0 j (fun i=>queryWord i.val) (fun _=>oneBF) left right).trans
      (congrArg value32 query_dot_words)
  change Cell.mk .real (M.cast (some .fp32) .real .real (dot rest .fp32 a b (0,j,PUnit.unit)))=_
  rw [computed]
  rfl

def resultWord (candidate : Bool) : FP.Value .bf16 :=
  if candidate then one16 else nan16

def probWord (candidate : Bool) (key : Nat) : FP.Value .bf16 :=
  if candidate then (if key=0 then one16 else zero16) else nan16

theorem probability_cast (candidate : Bool) (key : Nat) :
    FP.cast .bf16 .ieeeValue (probability candidate key)=probWord candidate key := by
  cases candidate
  · exact (congrArg (FP.cast .bf16 .ieeeValue) (probability_old key)).trans narrow_nan
  · rw [probability_new]
    by_cases z : key=0
    · simp [indicator,probWord,z,narrow_one]
    · simp [indicator,probWord,z,narrow_zero]

theorem original8_first_output (rest : Algebra Carrier) (s : State Carrier)
    (p : ∀ k : Fin 128, (s.mem "vto_copy_1" k.val).read .bf16=value16 nan16)
    (v : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    original8Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 nan16) := by
  let a := original8InputA s 0
  let b := original8InputB s 0
  have left (i : Fin 128) : a (0,i,PUnit.unit)=value16 nan16 := by
    change (s.mem "vto_copy_1" (original8AddrA 0 0 i.val)).read .bf16=_
    have address : original8AddrA 0 0 i.val=i.val := by
      have hi:=i.isLt
      unfold original8AddrA
      omega
    rw [address]
    exact p i
  have right (i : Fin 128) : b (i,0,PUnit.unit)=value16 one16 := v _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 nan32 :=
    (ordered_words rest a b 0 0 (fun _=>nan16) (fun _=>one16) left right).trans
      (congrArg value32 old_output_dot)
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_nan

theorem candidate8_first_output (rest : Algebra Carrier) (s : State Carrier)
    (p : ∀ k : Fin 128, (s.mem "candidate_vto_copy_2" k.val).read .bf16=value16 (probWord Bool.true k.val))
    (v : ∀ i, (s.mem "input2" i).read .bf16=value16 one16) :
    candidate8Matrix rest s 0 (0,0,PUnit.unit)=Cell.mk .bf16 (value16 one16) := by
  let a := candidate8InputA s 0
  let b := candidate8InputB s 0
  have left (i : Fin 128) : a (0,i,PUnit.unit)=value16 (if i.val=0 then one16 else zero16) := by
    change (s.mem "candidate_vto_copy_2" (candidate8AddrA 0 0 i.val)).read .bf16=_
    have address : candidate8AddrA 0 0 i.val=i.val := by
      have hi:=i.isLt
      unfold candidate8AddrA
      omega
    rw [address]
    exact p i
  have right (i : Fin 128) : b (i,0,PUnit.unit)=value16 one16 := v _
  have computed : dot rest .bf16 a b (0,0,PUnit.unit)=value32 one32 :=
    (ordered_words rest a b 0 0 (fun i=>if i.val=0 then one16 else zero16) (fun _=>one16) left right).trans
      (congrArg value32 (dot_indicator 127))
  change Cell.mk .bf16 ((selected rest).cast none .fp32 .bf16 (dot rest .bf16 a b (0,0,PUnit.unit)))=_
  rw [computed]
  exact congrArg (Cell.mk .bf16 ∘ value16) narrow_one

#axiomsClean ordered_widened_words
#axiomsClean original2_first_scores
#axiomsClean candidate2_first_scores
#axiomsClean probability_cast
#axiomsClean original8_first_output
#axiomsClean candidate8_first_output
end
end VeriTile.Triton.FP.TEMlaPair.Forward
