import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.Words
import bench.pretrain_kernels.tasks.local_cross_entropy_ignore_dx.Proofs.FP.OriginalExec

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

theorem verify_original_0 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "parameter1" j.val=(oneCell)) (i : Fin span) :
    (originalStage0Exec rest span s).val.mem "vge" i.val=(activeCell) := by
  have rd0 : s.mem "parameter1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (oneCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage0Exec]
  rw [dense_at span "vge" _ _ i.val i.isLt]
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

theorem verify_original_1 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vge" j.val=(activeCell))
    (v1 : ∀ j : Fin 256, s.mem "parameter0" j.val=(labelCell)) (i : Fin span) :
    (originalStage1Exec rest span s).val.mem "vwhere" i.val=(labelCell) := by
  have rd0 : s.mem "vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (activeCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "parameter0" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage1Exec]
  rw [dense_at span "vwhere" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_2 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vge" j.val=(activeCell))
    (v1 : ∀ j : Fin 256, s.mem "vwhere" j.val=(labelCell)) (i : Fin span) :
    (originalStage2Exec rest span s).val.mem "vwhere_1" i.val=(labelCell) := by
  have rd0 : s.mem "vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (activeCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vwhere" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage2Exec]
  rw [dense_at span "vwhere_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_3 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "input0" j.val=(posStorage)) (i : Fin span) :
    (originalStage3Exec rest span s).val.mem "vto_copy" i.val=(zeroCell) := by
  have rd0 : s.mem "input0" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (posStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage3Exec]
  rw [dense_at span "vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_4 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vto_copy" j.val=(zeroCell)) (i : Fin span) :
    (originalStage4Exec rest span s).val.mem "vmax_1_value" i.val=(zeroCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) = (zeroCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)),by omega⟩
  simp only [originalStage4Exec]
  rw [dense_at span "vmax_1_value" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  exact congrArg (Cell.mk .real) (uniform_maximum rest (some .fp32) span (i,PUnit.unit))

theorem verify_original_5 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vto_copy" j.val=(zeroCell)) (i : Fin span) :
    (originalStage5Exec rest span s).val.mem "vmax_1_index" i.val=(labelCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "vto_copy" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)) = (zeroCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + (j.2.1.val % 1024)),by omega⟩
  simp only [originalStage5Exec]
  rw [dense_at span "vmax_1_index" _ _ i.val i.isLt]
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

theorem verify_original_6 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vto_copy" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vmax_1_value" j.val=(zeroCell)) (i : Fin span) :
    (originalStage6Exec rest span s).val.mem "vsub" i.val=(zeroCell) := by
  have rd0 : s.mem "vto_copy" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [originalStage6Exec]
  rw [dense_at span "vsub" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_7 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vsub" j.val=(zeroCell)) (i : Fin span) :
    (originalStage7Exec rest span s).val.mem "vexp" i.val=(oneCell) := by
  have rd0 : s.mem "vsub" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage7Exec]
  rw [dense_at span "vexp" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_8 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vexp" j.val=(oneCell)) (i : Fin span) :
    (originalStage8Exec rest span s).val.mem "vsum_1" i.val=(countCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "vexp" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val) = (oneCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val),by omega⟩
  simp only [originalStage8Exec]
  rw [dense_at span "vsum_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  exact congrArg (Cell.mk .real) (uniform_sum_one rest (some .fp32) span (i,PUnit.unit))

theorem verify_original_9 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "input1" j.val=(negStorage)) (i : Fin span) :
    (originalStage9Exec rest span s).val.mem "vto_copy_1" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "input1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage9Exec]
  rw [dense_at span "vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_10 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vge" j.val=(activeCell))
    (v1 : ∀ j : Fin 256, s.mem "vto_copy_1" j.val=(negativeZeroCell)) (i : Fin span) :
    (originalStage10Exec rest span s).val.mem "vwhere_3" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "vge" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (activeCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vto_copy_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage10Exec]
  rw [dense_at span "vwhere_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_11 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vwhere_3" j.val=(negativeZeroCell)) (i : Fin span) :
    (originalStage11Exec rest span s).val.mem "vneg_1" i.val=(zeroCell) := by
  have rd0 : s.mem "vwhere_3" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage11Exec]
  rw [dense_at span "vneg_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_12 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vneg_1" j.val=(zeroCell)) (i : Fin span) :
    (originalStage12Exec rest span s).val.mem "vneg_2" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "vneg_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage12Exec]
  rw [dense_at span "vneg_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_13 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vto_copy" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vmax_1_value" j.val=(zeroCell)) (i : Fin span) :
    (originalStage13Exec rest span s).val.mem "vsub_3" i.val=(zeroCell) := by
  have rd0 : s.mem "vto_copy" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "vmax_1_value" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [originalStage13Exec]
  rw [dense_at span "vsub_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_14 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vsub_3" j.val=(zeroCell)) (i : Fin span) :
    (originalStage14Exec rest span s).val.mem "vexp_1" i.val=(oneCell) := by
  have rd0 : s.mem "vsub_3" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage14Exec]
  rw [dense_at span "vexp_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_15 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vneg_2" j.val=(negativeZeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vsum_1" j.val=(countCell)) (i : Fin span) :
    (originalStage15Exec rest span s).val.mem "vdiv" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "vneg_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vsum_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (countCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage15Exec]
  rw [dense_at span "vdiv" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_16 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vdiv" j.val=(negativeZeroCell))
    (v1 : ∀ j : Fin 262144, s.mem "vexp_1" j.val=(oneCell)) (i : Fin span) :
    (originalStage16Exec rest span s).val.mem "vmul" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "vdiv" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  have rd1 : s.mem "vexp_1" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (oneCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage16Exec]
  rw [dense_at span "vmul" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_17 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vmul" j.val=(negativeZeroCell)) (i : Fin span) :
    (originalStage17Exec rest span s).val.mem "vneg_3" i.val=(zeroCell) := by
  have rd0 : s.mem "vmul" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage17Exec]
  rw [dense_at span "vneg_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_18 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vneg_3" j.val=(zeroCell)) (i : Fin span) :
    (originalStage18Exec rest span s).val.mem "vsum_2" i.val=(zeroCell) := by
  have rd0 (j : TileIndex [span,1024]) : s.mem "vneg_3" ((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val) = (zeroCell) := by
    have j0 := j.1.isLt
    have j1 := j.2.1.isLt
    exact v0 ⟨((((j.1.val / 2) % 128) * 2048) + ((j.1.val % 2) * 1024) + j.2.1.val),by omega⟩
  simp only [originalStage18Exec]
  rw [dense_at span "vsum_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  exact congrArg (Cell.mk .real) (uniform_sum_zero rest (some .fp32) span (i,PUnit.unit))

theorem verify_original_19 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vneg_2" j.val=(negativeZeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vsum_2" j.val=(zeroCell)) (i : Fin span) :
    (originalStage19Exec rest span s).val.mem "vadd" i.val=(zeroCell) := by
  have rd0 : s.mem "vneg_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vsum_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage19Exec]
  rw [dense_at span "vadd" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_20 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vneg_3" j.val=(zeroCell)) (i : Fin span) :
    (originalStage20Exec rest span s).val.mem "vneg_4" i.val=(negativeZeroCell) := by
  have rd0 : s.mem "vneg_3" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage20Exec]
  rw [dense_at span "vneg_4" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_21 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vneg_1" j.val=(zeroCell)) (i : Fin span) :
    (originalStage21Exec rest span s).val.mem "vscatter_add" i.val=(zeroCell) := by
  have rd0 : s.mem "vneg_1" ((((((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2) % 128) * 2) + (i.val % 2) + 0) % 2)),by omega⟩
  simp only [originalStage21Exec]
  rw [dense_at span "vscatter_add" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]
  have normalized : s.mem "vneg_1" ((i.val/2%128*2+i.val%2)/2%128*2+i.val%2)=zeroCell := by
    have hi := i.isLt
    exact v0 ⟨_,by omega⟩
  simp only [normalized,zeroCell,read_written,add_model,add_positive_zeros]

theorem verify_original_23 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vscatter_add" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vgather_1" j.val=(negativeZeroCell)) (i : Fin span) :
    (originalStage23Exec rest span s).val.mem "vadd_1" i.val=(zeroCell) := by
  have rd0 : s.mem "vscatter_add" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vgather_1" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage23Exec]
  rw [dense_at span "vadd_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_24 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vneg_4" j.val=(negativeZeroCell)) (i : Fin span) :
    (originalStage24Exec rest span s).val.mem "vadd_2" i.val=(zeroCell) := by
  have rd0 : s.mem "vneg_4" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (negativeZeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage24Exec]
  rw [dense_at span "vadd_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_25 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vadd_2" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vwhere_1" j.val=(labelCell))
    (v2 : ∀ j : Fin 256, s.mem "vadd_1" j.val=(zeroCell)) (i : Fin span) :
    (originalStage25Exec rest span s).val.mem "vscatter" i.val=(zeroCell) := by
  have rd0 : s.mem "vadd_2" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "vwhere_1" ((((((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) / 2) % 128) * 2) + (((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2) + 0) % 2)),by omega⟩
  have rd2 : s.mem "vadd_1" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v2 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [originalStage25Exec]
  rw [dense_at span "vscatter" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,rd2,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]

theorem verify_original_27 (rest : Algebra Carrier) (span : Nat) (bounded : span≤256)
    (s : State Carrier)
    (v0 : ∀ j : Fin 256, s.mem "vgather_2" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vadd" j.val=(zeroCell)) (i : Fin span) :
    (originalStage27Exec rest span s).val.mem "vadd_3" i.val=(zeroCell) := by
  have rd0 : s.mem "vgather_2" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  have rd1 : s.mem "vadd" ((((i.val / 2) % 128) * 2) + (i.val % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2) % 128) * 2) + (i.val % 2)),by omega⟩
  simp only [originalStage27Exec]
  rw [dense_at span "vadd_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_28 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vscatter" j.val=(zeroCell)) (i : Fin span) :
    (originalStage28Exec rest span s).val.mem "vadd_4" i.val=(zeroCell) := by
  have rd0 : s.mem "vscatter" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage28Exec]
  rw [dense_at span "vadd_4" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_29 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vadd_4" j.val=(zeroCell))
    (v1 : ∀ j : Fin 256, s.mem "vmax_1_index" j.val=(labelCell))
    (v2 : ∀ j : Fin 256, s.mem "vadd_3" j.val=(zeroCell)) (i : Fin span) :
    (originalStage29Exec rest span s).val.mem "vscatter_1" i.val=(zeroCell) := by
  have rd0 : s.mem "vadd_4" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  have rd1 : s.mem "vmax_1_index" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (labelCell) := by
    have j0 := i.isLt
    exact v1 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  have rd2 : s.mem "vadd_3" ((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)) = (zeroCell) := by
    have j0 := i.isLt
    exact v2 ⟨((((i.val / 2048) % 128) * 2) + ((i.val / 1024) % 2)),by omega⟩
  simp only [originalStage29Exec]
  rw [dense_at span "vscatter_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,rd1,rd2,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self]

theorem verify_original_30 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vscatter_1" j.val=(zeroCell)) (i : Fin span) :
    (originalStage30Exec rest span s).val.mem "vto_copy_2" i.val=(posStorage) := by
  have rd0 : s.mem "vscatter_1" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (zeroCell) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage30Exec]
  rw [dense_at span "vto_copy_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

theorem verify_original_31 (rest : Algebra Carrier) (span : Nat) (bounded : span≤262144)
    (s : State Carrier)
    (v0 : ∀ j : Fin 262144, s.mem "vto_copy_2" j.val=(posStorage)) (i : Fin span) :
    (originalStage31Exec rest span s).val.mem "out" i.val=(posStorage) := by
  have rd0 : s.mem "vto_copy_2" ((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)) = (posStorage) := by
    have j0 := i.isLt
    exact v0 ⟨((((i.val / 2048) % 128) * 2048) + (((i.val / 1024) % 2) * 1024) + (i.val % 1024)),by omega⟩
  simp only [originalStage31Exec]
  rw [dense_at span "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,integralFloorDiv,id_eq,Int.natCast_inj,Nat.add_zero,rd0,zeroCell,negativeZeroCell,oneCell,countCell,labelCell,probabilityCell,
    deficitCell,posStorage,negStorage,read_written,load_identity,real_cast_identity,
    uniform_zero_exp,widen_model,narrow_model,widen_positive_zero,widen_negative_zero,
    narrow_positive_zero,narrow_negative_zero,add_model,sub_model,div_model,mul_model,neg_model,
    realLiteralZeroDecimal,realLiteralOneDecimal,subtract_zero,count_subtract,count_divide,
    add_signed_zero,add_zero_negative,add_positive_zeros,divide_signed_zero,multiply_signed_zero,
    positive_negative_zero,negative_positive_zero,activeCell,decide_true,if_true,if_pos,ite_self] <;> rfl

end
end VeriTile.Triton.FP.LocalCrossEntropyIgnoreDX
