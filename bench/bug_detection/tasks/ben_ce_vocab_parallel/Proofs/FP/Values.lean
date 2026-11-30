import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.Execution
import bench.bug_detection.tasks.ben_ce_vocab_parallel.Proofs.FP.Words

namespace VeriTile.Triton.FP.VocabParallel
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 zero32 zero16 one32 inf32)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def witnessState : State Carrier where
  mem := fun q off =>
    if q="x" then Cell.mk .bf16 (value16 (input16 off))
    else if q="target" then Cell.mk .nat 0 else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

theorem target_zero (r : Nat) : target witnessState r=0 := by
  simp [target,witnessState]

theorem load_word (rest : Algebra Carrier) (off : Nat) :
    load32 (model rest) witnessState off=value32 (input32 off) := by
  have cell : (witnessState.mem "x" off).read .bf16 = value16 (input16 off) := by simp [witnessState]
  unfold load32
  rw [cell]
  exact congrArg value32 (widen_word off)

theorem matrix_word (rest : Algebra Carrier) (rows cols start : Nat) (i : TileIndex [rows,cols]) :
    matrix (model rest) rows 1024 cols start witnessState i =
      value32 (input32 (start+i.2.1.val)) := by
  unfold matrix
  rw [load_word]
  unfold input32
  have col : (i.1.val*1024+start+i.2.1.val)%512=(start+i.2.1.val)%512 := by omega
  rw [col]

theorem max_word (rest : Algebra Carrier) (rows cols start : Nat) (aligned : start%512=0) (r : Fin rows) :
    maxAt (model rest) rows 1024 (cols+1) start witnessState (r,PUnit.unit)=value32 high32 := by
  let tile := matrix (model rest) rows 1024 (cols+1) start witnessState
  have lanes : (fun j : Fin (cols+1) => (tile (r,j,PUnit.unit)).2) =
      (fun j => input32 (start+j.val)) := by
    funext j
    exact congrArg Prod.snd (matrix_word rest rows (cols+1) start (r,j,PUnit.unit))
  have agree := congrArg (fun words : Fin (cols+1) → FP.Value .fp32 => value32
    ((List.finRange (cols+1)).foldl (fun acc j => FP.MaximumExact.maximumValue acc (words j)) inf32)) lanes
  exact agree.trans (congrArg value32 (column_max start cols aligned))

theorem exp_at_lane (rest : Algebra Carrier) (rows cols start : Nat) (aligned : start%512=0)
    (r : Fin rows) (j : Fin (cols+1)) :
    expAt (model rest) rows 1024 (cols+1) start witnessState (r,j,PUnit.unit)=
      value32 (expWord (start+j.val)) := by
  unfold expAt
  rw [matrix_word rest rows (cols+1) start (r,j,PUnit.unit),max_word rest rows cols start aligned r]
  exact exp_lane rest (start+j.val)

theorem sum_word (rest : Algebra Carrier) (rows cols start : Nat) (aligned : start%512=0)
    (r : Fin rows) (word : FP.Value .fp32)
    (total : (List.finRange (cols+1)).foldl (fun acc j => sumWord acc (start+j.val)) zero32=word) :
    sumAt (model rest) rows 1024 (cols+1) start witnessState (r,PUnit.unit)=value32 word := by
  let exps := expAt (model rest) rows 1024 (cols+1) start witnessState
  have lanes : (fun j : Fin (cols+1) => (exps (r,j,PUnit.unit)).2) =
      (fun j => expWord (start+j.val)) := by
    funext j
    exact congrArg Prod.snd (exp_at_lane rest rows cols start aligned r j)
  have agree := congrArg (fun words : Fin (cols+1) → FP.Value .fp32 => value32
    ((List.finRange (cols+1)).foldl (fun acc j => FP.add .ieeeValue acc (words j)) zero32)) lanes
  exact agree.trans (congrArg value32 total)

theorem full_lse (rest : Algebra Carrier) (rows : Nat) (r : Fin rows) :
    lse (model rest) rows 1024 1024 0 witnessState (r,PUnit.unit)=value32 originalLSE := by
  unfold lse
  rw [max_word rest rows 1023 0 (by decide) r,sum_word rest rows 1023 0 (by decide) r four
    (by simpa only [Nat.zero_add] using whole_sum),log4_model]
  exact congrArg value32 add_log4

theorem part_lse (rest : Algebra Carrier) (rows start : Nat) (aligned : start%512=0) (r : Fin rows) :
    lse (model rest) rows 1024 512 start witnessState (r,PUnit.unit)=value32 originalLSE := by
  unfold lse
  rw [max_word rest rows 511 start aligned r,sum_word rest rows 511 start aligned r twice
    (half_sum start aligned),log2_model]
  exact congrArg value32 add_log2

theorem join_word (rest : Algebra Carrier) :
    join (model rest) (value32 originalLSE) (value32 originalLSE)=value32 candidateLSE := by
  simp only [join,model_word_max,merge_max,model_word_sub,subtract_equal,zero_exp,
    model_word_add,add_units,log2_model,add_rounded_merge]

theorem output_word (rest : Algebra Carrier) (candidate : Bool) (rows : Nat) (r : Fin rows) :
    result (model rest) candidate rows 512 witnessState (r,PUnit.unit)=value16 (outputWord candidate) := by
  have targetWord : load32 (model rest) witnessState (r.val*(512+512)+target witnessState r.val)=
      value32 high32 := by
    rw [target_zero,load_word]
    unfold input32
    have high : (r.val*(512+512)+0)%512<2 := by omega
    rw [if_pos high]
  cases candidate
  · unfold result
    dsimp only
    rw [targetWord,if_neg Bool.false_ne_true,full_lse rest rows r]
    simp only [model_word_sub,model_word_cast,original_word]
  · unfold result
    dsimp only
    rw [targetWord,if_pos rfl,part_lse rest rows 0 (by decide) r,part_lse rest rows 512 (by decide) r,join_word]
    simp only [model_word_sub,model_word_cast,candidate_word]

#axiomsClean target_zero
#axiomsClean load_word
#axiomsClean matrix_word
#axiomsClean max_word
#axiomsClean sum_word
#axiomsClean full_lse
#axiomsClean part_lse
#axiomsClean join_word
#axiomsClean output_word
end
end VeriTile.Triton.FP.VocabParallel
