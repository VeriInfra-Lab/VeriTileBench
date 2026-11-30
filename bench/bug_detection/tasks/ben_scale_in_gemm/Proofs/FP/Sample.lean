import bench.bug_detection.tasks.ben_scale_in_gemm.Proofs.FP.Scalar

namespace VeriTile.Triton.FP.ScaleInGemm
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

def witnessState (seq : Nat) : State Carrier where
  mem := fun q off =>
    if q="q" then Cell.mk .bf16 (value16 (inputQ Bool.false (off%128)))
    else if q="k" then Cell.mk .bf16 (value16 (inputK seq off))
    else if q="v" then Cell.mk .bf16 (value16 (inputV seq off))
    else Cell.mk .bf16 (value16 zero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def rowFor (n : Nat) : Fin (n+2) := ⟨1,by omega⟩

theorem q_cell (seq off : Nat) :
    ((witnessState seq).mem "q" off).read .bf16 = value16 (inputQ Bool.false (off%128)) := by simp [witnessState]

theorem k_cell (seq off : Nat) :
    ((witnessState seq).mem "k" off).read .bf16 = value16 (inputK seq off) := by
  simp [witnessState,show ("k":RegionName)≠"q" by decide]

theorem v_cell (seq off : Nat) :
    ((witnessState seq).mem "v" off).read .bf16 = value16 (inputV seq off) := by
  simp [witnessState,show ("v":RegionName)≠"q" by decide,show ("v":RegionName)≠"k" by decide]

theorem q_at (n : Nat) (lane : Fin 128) :
    Generic.qValues (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,lane,PUnit.unit)=value16 (inputQ Bool.false lane.val) := by
  unfold Generic.qValues
  rw [q_cell]
  have off : ((0*(n+2)+(rowFor n).val)*128+lane.val)%128=lane.val := by
    simp only [rowFor,Fin.val_mk,Nat.zero_mul,Nat.zero_add,Nat.one_mul]
    omega
  rw [off]

theorem at_inside (n : Nat) (col : Fin (n+2)) (lane : Fin 128) :
    col.val*128+lane.val < (n+2)*128 := by
  have next := Nat.mul_le_mul_right 128 (Nat.succ_le_of_lt col.isLt)
  rw [Nat.succ_mul] at next
  exact (Nat.add_lt_add_left lane.isLt _).trans_le next

theorem k_at (n : Nat) (col : Fin (n+2)) (lane : Fin 128) :
    Generic.kValues (witnessState (n+2)).mem (n+2) 128 0 (lane,col,PUnit.unit)=
      value16 (if lane.val=0 ∧ decide (col.val=0) then k16 else zero16) := by
  unfold Generic.kValues
  rw [k_cell]
  simp only [Nat.zero_mul,Nat.zero_add,inputK,Nat.mod_eq_of_lt (at_inside n col lane),decide_eq_true_eq]
  have zero : col.val*128+lane.val=0 ↔ lane.val=0 ∧ col.val=0 := by omega
  simp only [zero]

theorem scaled_at (rest : Algebra Carrier) (n : Nat) (lane : Fin 128) :
    scaledQuery rest (witnessState (n+2)).mem (n+2) 128 0 (rowFor n,lane,PUnit.unit)=
      value16 (inputQ Bool.true lane.val) := by
  unfold scaledQuery
  rw [q_at n lane,model_scale]
  exact scale_query_word rest lane.val

def queries (rest : Algebra Carrier) (candidate : Bool) (n : Nat) : Values Carrier .bf16 [n+2,128] :=
  if candidate then scaledQuery rest (witnessState (n+2)).mem (n+2) 128 0
  else Generic.qValues (witnessState (n+2)).mem (n+2) 128 0

theorem dot_at (rest : Algebra Carrier) (candidate : Bool) (n : Nat) (col : Fin (n+2)) :
    dotOracle rest (queries rest candidate n) (Generic.kValues (witnessState (n+2)).mem (n+2) 128 0)
      (rowFor n,col,PUnit.unit)=value32 (rawDot candidate col.val) := by
  let k := Generic.kValues (witnessState (n+2)).mem (n+2) 128 0
  have left (lane : Fin 128) : queries rest candidate n (rowFor n,lane,PUnit.unit) =
      value16 (inputQ candidate lane.val) := by
    cases candidate
    · exact q_at n lane
    · exact scaled_at rest n lane
  have words := ordered_words rest (queries rest candidate n) k (rowFor n) col (fun j=>inputQ candidate j.val)
    (fun j=>if j.val=0 ∧ decide (col.val=0) then k16 else zero16) left (k_at n col)
  have raw := dot_qk 127 candidate (decide (col.val=0))
  simpa only [Bool.decide_coe,decide_eq_true_eq,rawDot] using words.trans (congrArg value32 raw)

theorem v_at (n : Nat) (col : Fin (n+2)) :
    Generic.vValues (witnessState (n+2)).mem (n+2) 128 0 (col,(0:Fin 128),PUnit.unit) =
      value16 (sparseV col.val) := by
  unfold Generic.vValues
  rw [v_cell]
  have inside : col.val*128 < (n+2)*128 := Nat.mul_lt_mul_of_pos_right col.isLt (by decide)
  simp only [Nat.zero_mul,Nat.zero_add,Fin.val_zero,Nat.add_zero,inputV,sparseV,
    Nat.mod_eq_of_lt inside,Nat.mul_eq_zero,show (128:Nat)≠0 by decide,or_false]

#axiomsClean q_at
#axiomsClean k_at
#axiomsClean dot_at
#axiomsClean v_at
end
end VeriTile.Triton.FP.ScaleInGemm
