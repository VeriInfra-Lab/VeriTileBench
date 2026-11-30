import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.AngleWords
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateRotationCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.HeadWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotationWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 plus16 minus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (one32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CandidateRotationCode

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false

private abbrev one16 := FP.cast .bf16 .ieeeValue one32

def alternating (i : Nat) : FP.Value .bf16 :=
  if i % 2 < 1 then minus16 else plus16

private theorem mul_unit : FP.mul .ieeeValue plus16 one16 = plus16 := by decide +kernel

private theorem mul_signed_zero (i : Nat) : FP.mul .ieeeValue (alternating i) plus16 = alternating i := by
  unfold alternating
  split <;> decide +kernel

private theorem add_signed_zero (i : Nat) : FP.add .ieeeValue plus16 (alternating i) = plus16 := by
  unfold alternating
  split <;> decide +kernel

theorem QueryOdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 512 ≤ rows)
    (negate : (model M).unary none (.neg .bf16) (store16 plus16) = store16 minus16)
    (input : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0))))) :
    MemoryAs (QueryOdd.evaluate M rows s).val "candidate_vneg" 512 (fun _ => bf minus16) := by
  intro i inside
  have address : i / 256 % 2 * 196608 + i / 512 % 128 * 1536 + i / 32 % 8 * 192 + i % 32 * 2 + 129 = (i / 256 % 2) * 196608 + i / 32 % 8 * 192 + i % 32 * 2 + 129 := by omega
  have off : ¬ (((i / 256 % 2) * 196608 + i / 32 % 8 * 192 + i % 32 * 2 + 129) % 192 = 0) := by omega
  simp only [QueryOdd.evaluate]
  rw [dense_at rows "candidate_vneg" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, input _ (by omega), read_bf, decide_eq_false off]
  rw [AngleWords.cast_same]
  exact congrArg (Cell.mk .bf16) negate

theorem QueryExchange (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 1024 ≤ rows)
    (odd : MemoryAs s "candidate_vneg" 512 (fun _ => bf minus16))
    (even : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0))))) :
    MemoryAs (QueryExchange.evaluate M rows s).val "candidate_vstack" 1024
      (fun i => bf (alternating i)) := by
  intro i inside
  have oddFit : i / 1024 % 128 * 512 + i / 512 % 2 * 256 + i / 64 % 8 * 32 + i / 2 % 32 < 512 := by omega
  have address : i / 512 % 2 * 196608 + i / 1024 % 128 * 1536 + i / 64 % 8 * 192 + i / 2 % 32 * 2 + 128 = i / 512 % 2 * 196608 + i / 64 % 8 * 192 + i / 2 % 32 * 2 + 128 := by omega
  have off : ¬ ((i / 512 % 2 * 196608 + i / 64 % 8 * 192 + i / 2 % 32 * 2 + 128) % 192 = 0) := by omega
  simp only [QueryExchange.evaluate]
  rw [dense_at rows "candidate_vstack" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  unfold alternating
  by_cases evenLane : i % 2 = 0
  · have first : i % 2 < 1 := by omega
    rw [if_pos evenLane, odd _ oddFit, read_bf, if_pos first]
    rfl
  · have second : ¬ i % 2 < 1 := by omega
    rw [if_neg evenLane, address, even _ (by omega), read_bf, decide_eq_false off, if_neg second]
    rfl

theorem QueryDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 1024 ≤ rows)
    (input : MemoryAs s "candidate_vmm_1" 393216 (fun j => bf (headLane Bool.true (decide (j % 192 = 0)))))
    (trig : MemoryAs s "candidate_vto_copy_24" 64 (fun _ => bf one16)) :
    MemoryAs (QueryDirect.evaluate M rows s).val "candidate_vmul_19" 1024
      (fun _ => bf plus16) := by
  intro i inside
  have trigAddr : i / 1024 % 128 * 64 + i % 64 = i % 64 := by omega
  have address : i / 512 % 2 * 196608 + i / 1024 % 128 * 1536 + i / 64 % 8 * 192 + i % 64 + 128 = i / 512 % 2 * 196608 + i / 64 % 8 * 192 + i % 64 + 128 := by omega
  have off : ¬ ((i / 512 % 2 * 196608 + i / 64 % 8 * 192 + i % 64 + 128) % 192 = 0) := by omega
  simp only [QueryDirect.evaluate]
  rw [dense_at rows "candidate_vmul_19" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, trigAddr, input _ (by omega), trig _ (by omega)]
  simp only [read_bf, decide_eq_false off]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf mul_unit

theorem QueryCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 1024 ≤ rows)
    (input : MemoryAs s "candidate_vstack" 1024 (fun i => bf (alternating i)))
    (trig : MemoryAs s "candidate_vto_copy_25" 64 (fun _ => bf plus16)) :
    MemoryAs (QueryCross.evaluate M rows s).val "candidate_vmul_20" 1024
      (fun i => bf (alternating i)) := by
  intro i inside
  let base := i / 1024 % 128 * 1024 + i / 512 % 2 * 512 + i / 64 % 8 * 64
  let flat := base + i % 64
  have address : base + flat / 2 % 32 * 2 + flat % 2 = i := by
    dsimp [base, flat]
    omega
  have trigAddr : i / 1024 % 128 * 64 + i % 64 = i % 64 := by omega
  simp only [QueryCross.evaluate]
  rw [dense_at rows "candidate_vmul_20" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change bf (FP.mul .ieeeValue ((s.mem _ (base + flat / 2 % 32 * 2 + flat % 2)).read .bf16).bf
    ((s.mem _ (i / 1024 % 128 * 64 + i % 64)).read .bf16).bf) = _
  rw [address, trigAddr, input i inside, trig _ (by omega)]
  simp only [read_bf]
  exact congrArg bf (mul_signed_zero i)

theorem QueryAdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 1024 ≤ rows)
    (left : MemoryAs s "candidate_vmul_19" 1024 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vmul_20" 1024 (fun i => bf (alternating i))) :
    MemoryAs (QueryAdd.evaluate M rows s).val "candidate_vadd_4" 1024
      (fun _ => bf plus16) := by
  intro i inside
  have index : i / 1024 % 128 * 1024 + i / 512 % 2 * 512 + i / 64 % 8 * 64 + i % 64 = i := by omega
  simp only [QueryAdd.evaluate]
  rw [dense_at rows "candidate_vadd_4" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [index, left i inside, right i inside]
  simp only [read_bf]
  exact congrArg bf (add_signed_zero i)

#axiomsClean QueryOdd

#axiomsClean QueryExchange

#axiomsClean QueryDirect

#axiomsClean QueryCross

#axiomsClean QueryAdd

theorem KeyOdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (negate : (model M).unary none (.neg .bf16) (store16 plus16) = store16 minus16)
    (input : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512))))) :
    MemoryAs (KeyOdd.evaluate M rows s).val "candidate_vneg_1" 64 (fun _ => bf minus16) := by
  intro i inside
  have address : i / 32 % 2 * 73728 + i / 64 % 128 * 576 + i % 32 * 2 + 513 = (i / 32 % 2) * 73728 + i % 32 * 2 + 513 := by omega
  have off : ¬ (((i / 32 % 2) * 73728 + i % 32 * 2 + 513) % 576 < 512) := by omega
  simp only [KeyOdd.evaluate]
  rw [dense_at rows "candidate_vneg_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, input _ (by omega), read_bf, decide_eq_false off]
  rw [AngleWords.cast_same]
  exact congrArg (Cell.mk .bf16) negate

theorem KeyExchange (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (odd : MemoryAs s "candidate_vneg_1" 64 (fun _ => bf minus16))
    (even : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512))))) :
    MemoryAs (KeyExchange.evaluate M rows s).val "candidate_vstack_1" 128
      (fun i => bf (alternating i)) := by
  intro i inside
  have oddFit : i / 128 % 128 * 64 + i / 64 % 2 * 32 + i / 2 % 32 < 64 := by omega
  have address : i / 64 % 2 * 73728 + i / 128 % 128 * 576 + i / 2 % 32 * 2 + 512 = i / 64 % 2 * 73728 + i / 2 % 32 * 2 + 512 := by omega
  have off : ¬ ((i / 64 % 2 * 73728 + i / 2 % 32 * 2 + 512) % 576 < 512) := by omega
  simp only [KeyExchange.evaluate]
  rw [dense_at rows "candidate_vstack_1" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  unfold alternating
  by_cases evenLane : i % 2 = 0
  · have first : i % 2 < 1 := by omega
    rw [if_pos evenLane, odd _ oddFit, read_bf, if_pos first]
    rfl
  · have second : ¬ i % 2 < 1 := by omega
    rw [if_neg evenLane, address, even _ (by omega), read_bf, decide_eq_false off, if_neg second]
    rfl

theorem KeyDirect (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (input : MemoryAs s "candidate_vmm_2" 147456 (fun j => bf (initialLatent (decide (j % 576 < 512)))))
    (trig : MemoryAs s "candidate_vto_copy_26" 64 (fun _ => bf one16)) :
    MemoryAs (KeyDirect.evaluate M rows s).val "candidate_vmul_21" 128
      (fun _ => bf plus16) := by
  intro i inside
  have trigAddr : i / 128 % 128 * 64 + i % 64 = i % 64 := by omega
  have address : i / 64 % 2 * 73728 + i / 128 % 128 * 576 + i % 64 + 512 = i / 64 % 2 * 73728 + i % 64 + 512 := by omega
  have off : ¬ ((i / 64 % 2 * 73728 + i % 64 + 512) % 576 < 512) := by omega
  simp only [KeyDirect.evaluate]
  rw [dense_at rows "candidate_vmul_21" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, trigAddr, input _ (by omega), trig _ (by omega)]
  simp only [read_bf, decide_eq_false off]
  change bf (FP.mul .ieeeValue plus16 one16) = bf plus16
  exact congrArg bf mul_unit

theorem KeyCross (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (input : MemoryAs s "candidate_vstack_1" 128 (fun i => bf (alternating i)))
    (trig : MemoryAs s "candidate_vto_copy_27" 64 (fun _ => bf plus16)) :
    MemoryAs (KeyCross.evaluate M rows s).val "candidate_vmul_22" 128
      (fun i => bf (alternating i)) := by
  intro i inside
  let base := i / 128 % 128 * 128 + i / 64 % 2 * 64
  let flat := base + i % 64
  have address : base + flat / 2 % 32 * 2 + flat % 2 = i := by
    dsimp [base, flat]
    omega
  have trigAddr : i / 128 % 128 * 64 + i % 64 = i % 64 := by omega
  simp only [KeyCross.evaluate]
  rw [dense_at rows "candidate_vmul_22" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  change bf (FP.mul .ieeeValue ((s.mem _ (base + flat / 2 % 32 * 2 + flat % 2)).read .bf16).bf
    ((s.mem _ (i / 128 % 128 * 64 + i % 64)).read .bf16).bf) = _
  rw [address, trigAddr, input i inside, trig _ (by omega)]
  simp only [read_bf]
  exact congrArg bf (mul_signed_zero i)

theorem KeyAdd (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 128 ≤ rows)
    (left : MemoryAs s "candidate_vmul_21" 128 (fun _ => bf plus16))
    (right : MemoryAs s "candidate_vmul_22" 128 (fun i => bf (alternating i))) :
    MemoryAs (KeyAdd.evaluate M rows s).val "candidate_vadd_5" 128
      (fun _ => bf plus16) := by
  intro i inside
  have index : i / 128 % 128 * 128 + i / 64 % 2 * 64 + i % 64 = i := by omega
  simp only [KeyAdd.evaluate]
  rw [dense_at rows "candidate_vadd_5" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [index, left i inside, right i inside]
  simp only [read_bf]
  exact congrArg bf (add_signed_zero i)

#axiomsClean KeyOdd

#axiomsClean KeyExchange

#axiomsClean KeyDirect

#axiomsClean KeyCross

#axiomsClean KeyAdd

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateRotationWords
