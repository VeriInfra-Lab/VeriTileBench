import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.CandidateExec

namespace VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph (Carrier value16 value32 one32 zero32)
noncomputable section
set_option maxRecDepth 18500
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem verify_candidate_0 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "parameter1" j.val=(oneCell)) (i : Fin span) :
    (candidateStage0Exec rest span s).val.mem "candidate_vge" i.val=(activeCell) := by
  have rd0 : s.mem "parameter1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (oneCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [candidateStage0Exec]
  rw [dense_at span "candidate_vge" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  rw [thresholdLiteral]
  change Cell.mk .bool (FP.lt .ieeeValue threshold one32 || FP.eq .ieeeValue threshold one32) = Cell.mk .bool Bool.true
  rw [one_ge_threshold]

theorem verify_candidate_1 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "candidate_vge" j.val=(activeCell))
    (v1 : ∀ j : Fin 256, s.mem "parameter0" j.val=(labelCell)) (i : Fin span) :
    (candidateStage1Exec rest span s).val.mem "candidate_vwhere" i.val=(labelCell) := by
  have rd0 : s.mem "candidate_vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (activeCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "parameter0" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [candidateStage1Exec]
  rw [dense_at span "candidate_vwhere" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_2 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "input0" j.val=(posStorage)) (i : Fin span) :
    (candidateStage2Exec rest span s).val.mem "candidate_vto_copy" i.val=(zeroCell) := by
  have rd0 : s.mem "input0" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (posStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage2Exec]
  rw [dense_at span "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_3 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vto_copy" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage3Exec rest span s).val.mem "candidate_vmax_1_value" i.val=(zeroCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "candidate_vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) = (zeroCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)),by omega⟩
  simp only [candidateStage3Exec]
  rw [dense_at span "candidate_vmax_1_value" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  exact congrArg (Cell.mk .real) (uniform_maximum rest (some .fp32) span (i,PUnit.unit))

theorem verify_candidate_4 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vto_copy" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage4Exec rest span s).val.mem "candidate_vmax_1_index" i.val=(labelCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "candidate_vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) = (zeroCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)),by omega⟩
  simp only [candidateStage4Exec]
  rw [dense_at span "candidate_vmax_1_index" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  change Cell.mk .int (Int.ofNat ((VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.best
    (n:=1024) (by decide) (fun _=>zero32)).val)) = Cell.mk .int 0
  rw [best_zero_value] <;> rfl

theorem verify_candidate_5 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vto_copy" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "candidate_vmax_1_value" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage5Exec rest span s).val.mem "candidate_vsub" i.val=(zeroCell) := by
  have rd0 : s.mem "candidate_vto_copy" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "candidate_vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [candidateStage5Exec]
  rw [dense_at span "candidate_vsub" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_6 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vsub" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage6Exec rest span s).val.mem "candidate_vexp" i.val=(oneCell) := by
  have rd0 : s.mem "candidate_vsub" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage6Exec]
  rw [dense_at span "candidate_vexp" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_7 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vexp" j.val=(oneCell)) (i : Fin span) :
    (candidateStage7Exec rest span s).val.mem "candidate_vsum_1" i.val=(countCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "candidate_vexp" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val) = (oneCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val),by omega⟩
  simp only [candidateStage7Exec]
  rw [dense_at span "candidate_vsum_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  exact congrArg (Cell.mk .real) (uniform_sum_one rest (some .fp32) span (i,PUnit.unit))

theorem verify_candidate_8 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "input1" j.val=(negStorage)) (i : Fin span) :
    (candidateStage8Exec rest span s).val.mem "candidate_vto_copy_1" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "input1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [candidateStage8Exec]
  rw [dense_at span "candidate_vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_9 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "input0" j.val=(posStorage)) (i : Fin span) :
    (candidateStage9Exec rest span s).val.mem "candidate_vto_copy_2" i.val=(zeroCell) := by
  have rd0 : s.mem "input0" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (posStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage9Exec]
  rw [dense_at span "candidate_vto_copy_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_10 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vto_copy_2" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "candidate_vmax_1_value" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage10Exec rest span s).val.mem "candidate_vsub_3" i.val=(zeroCell) := by
  have rd0 : s.mem "candidate_vto_copy_2" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "candidate_vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [candidateStage10Exec]
  rw [dense_at span "candidate_vsub_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_11 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vsub_3" j.val=(zeroCell)) (i : Fin span) :
    (candidateStage11Exec rest span s).val.mem "candidate_vexp_1" i.val=(oneCell) := by
  have rd0 : s.mem "candidate_vsub_3" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage11Exec]
  rw [dense_at span "candidate_vexp_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_12 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vexp_1" j.val=(oneCell))
    (v1 : ∀ j : Fin 256, s.mem "candidate_vsum_1" j.val=(countCell)) (i : Fin span) :
    (candidateStage12Exec rest span s).val.mem "candidate_vdiv" i.val=(probabilityCell) := by
  have rd0 : s.mem "candidate_vexp_1" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (oneCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "candidate_vsum_1" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (countCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [candidateStage12Exec]
  rw [dense_at span "candidate_vdiv" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_13 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "candidate_vwhere" j.val=(labelCell)) (i : Fin span) :
    (candidateStage13Exec rest span s).val.mem "candidate_veq" i.val=(Cell.mk .bool (decide (i.val%1024=0))) := by
  have rd0 : s.mem "candidate_vwhere" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [candidateStage13Exec]
  rw [dense_at span "candidate_veq" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  by_cases lane : i.val%1024=0
  · have integer : (i.val:Int)%1024=0 := by omega
    simp [lane,integer]
  · have integer : (i.val:Int)%1024≠0 := by omega
    simp [lane,integer]

theorem verify_candidate_14 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vdiv" j.val=(probabilityCell)) (i : Fin span) :
    (candidateStage14Exec rest span s).val.mem "candidate_vsub_4" i.val=(deficitCell) := by
  have rd0 : s.mem "candidate_vdiv" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (probabilityCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage14Exec]
  rw [dense_at span "candidate_vsub_4" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_15 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_veq" j.val=(Cell.mk .bool (decide (j.val%1024=0))))
    (v1 : ∀ j : Fin 262144, s.mem "candidate_vsub_4" j.val=(deficitCell))
    (v2 : ∀ j : Fin 262144, s.mem "candidate_vdiv" j.val=(probabilityCell)) (i : Fin span) :
    (candidateStage15Exec rest span s).val.mem "candidate_vwhere_3" i.val=(if i.val%1024=0 then deficitCell else probabilityCell) := by
  have rd0 : s.mem "candidate_veq" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (Cell.mk .bool (decide ((((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)))%1024=0))) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "candidate_vsub_4" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (deficitCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd2 : s.mem "candidate_vdiv" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (probabilityCell) := by
    have j0 := i.isLt
    exact v2 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage15Exec]
  rw [dense_at span "candidate_vwhere_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,rd2,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have laneIndex : i.val/2048%128*2048+i.val/1024%2*1024+i.val%1024=i.val := by
    have hi := i.isLt
    omega
  simp only [laneIndex]
  by_cases lane : i.val%1024=0 <;>
    simp only [lane,if_pos,if_neg,if_false,read_written,decide_true,decide_false,
      load_identity,real_cast_identity,mul_model,narrow_model,neg_times_upstream,pos_times_upstream,
      narrow_positive_zero,narrow_negative_zero] <;> rfl

theorem verify_candidate_16 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "candidate_vwhere" j.val=(labelCell)) (i : Fin span) :
    (candidateStage16Exec rest span s).val.mem "candidate_vne_1" i.val=(Cell.mk .bool Bool.true) := by
  have rd0 : s.mem "candidate_vwhere" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [candidateStage16Exec]
  rw [dense_at span "candidate_vne_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_candidate_17 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vwhere_3" j.val=(if j.val%1024=0 then deficitCell else probabilityCell))
    (v1 : ∀ j : Fin 256, s.mem "candidate_vto_copy_1" j.val=(negativeZeroCell)) (i : Fin span) :
    (candidateStage17Exec rest span s).val.mem "candidate_vmul" i.val=(if i.val%1024=0 then zeroCell else negativeZeroCell) := by
  have rd0 : s.mem "candidate_vwhere_3" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (if (((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)))%1024=0 then deficitCell else probabilityCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "candidate_vto_copy_1" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [candidateStage17Exec]
  rw [dense_at span "candidate_vmul" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have laneIndex : i.val/2048%128*2048+i.val/1024%2*1024+i.val%1024=i.val := by
    have hi := i.isLt
    omega
  simp only [laneIndex]
  by_cases lane : i.val%1024=0 <;>
    simp only [lane,if_pos,if_neg,if_false,read_written,decide_true,decide_false,
      load_identity,real_cast_identity,mul_model,narrow_model,neg_times_upstream,pos_times_upstream,
      narrow_positive_zero,narrow_negative_zero] <;> rfl

theorem verify_candidate_18 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "candidate_vne_1" j.val=(Cell.mk .bool Bool.true))
    (v1 : ∀ j : Fin 262144, s.mem "candidate_vmul" j.val=(if j.val%1024=0 then zeroCell else negativeZeroCell)) (i : Fin span) :
    (candidateStage18Exec rest span s).val.mem "candidate_vwhere_4" i.val=(if i.val%1024=0 then zeroCell else negativeZeroCell) := by
  have rd0 : s.mem "candidate_vne_1" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (Cell.mk .bool Bool.true) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  have rd1 : s.mem "candidate_vmul" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (if (((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)))%1024=0 then zeroCell else negativeZeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage18Exec]
  rw [dense_at span "candidate_vwhere_4" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have laneIndex : i.val/2048%128*2048+i.val/1024%2*1024+i.val%1024=i.val := by
    have hi := i.isLt
    omega
  simp only [laneIndex]
  by_cases lane : i.val%1024=0 <;>
    simp only [lane,if_pos,if_neg,if_false,read_written,decide_true,decide_false,
      load_identity,real_cast_identity,mul_model,narrow_model,neg_times_upstream,pos_times_upstream,
      narrow_positive_zero,narrow_negative_zero] <;> rfl

theorem verify_candidate_19 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vwhere_4" j.val=(if j.val%1024=0 then zeroCell else negativeZeroCell)) (i : Fin span) :
    (candidateStage19Exec rest span s).val.mem "candidate_vto_copy_3" i.val=(if i.val%1024=0 then posStorage else negStorage) := by
  have rd0 : s.mem "candidate_vwhere_4" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (if (((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)))%1024=0 then zeroCell else negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage19Exec]
  rw [dense_at span "candidate_vto_copy_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have laneIndex : i.val/2048%128*2048+i.val/1024%2*1024+i.val%1024=i.val := by
    have hi := i.isLt
    omega
  simp only [laneIndex]
  by_cases lane : i.val%1024=0 <;>
    simp only [lane,if_pos,if_neg,if_false,read_written,decide_true,decide_false,
      load_identity,real_cast_identity,mul_model,narrow_model,neg_times_upstream,pos_times_upstream,
      narrow_positive_zero,narrow_negative_zero] <;> rfl

theorem verify_candidate_20 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "candidate_vto_copy_3" j.val=(if j.val%1024=0 then posStorage else negStorage)) (i : Fin span) :
    (candidateStage20Exec rest span s).val.mem "out" i.val=(if i.val%1024=0 then posStorage else negStorage) := by
  have rd0 : s.mem "candidate_vto_copy_3" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (if (((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)))%1024=0 then posStorage else negStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [candidateStage20Exec]
  rw [dense_at span "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have laneIndex : i.val/2048%128*2048+i.val/1024%2*1024+i.val%1024=i.val := by
    have hi := i.isLt
    omega
  simp only [laneIndex]
  by_cases lane : i.val%1024=0 <;>
    simp only [lane,if_pos,if_neg,if_false,read_written,decide_true,decide_false,
      load_identity,real_cast_identity,mul_model,narrow_model,neg_times_upstream,pos_times_upstream,
      narrow_positive_zero,narrow_negative_zero] <;> rfl

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
