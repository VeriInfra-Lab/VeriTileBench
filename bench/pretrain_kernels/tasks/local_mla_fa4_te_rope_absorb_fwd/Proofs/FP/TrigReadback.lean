import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigPrecision
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateTrigCode
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateAngles

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.TrigReadback

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 plus16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32 one32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp witnessRest canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CandidateAngles (OriginLanes)
open CandidateTrigCode

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

private abbrev primitive (rest : Algebra Word) := witnessRest (AngleWords.profile rest)

private theorem first_angle_address (i : Nat) (first : i < 64) :
    i / 64 % 128 * 32 + ((i / 64 % 128 * 64 + i % 64) / 2) % 32 = i / 2 := by
  omega

private theorem first_row_index (i : Nat) (first : i < 64) :
    i / 64 % 128 * 64 + i % 64 = i := by
  omega

abbrev one16 : FP.Value .bf16 := FP.cast .bf16 .ieeeValue one32

theorem query_cosine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    MemoryAs (QueryCosine.evaluate (primitive rest) rows s).val "candidate_vcos_2" 64 (fun _ => fp one32) := by
  intro i inside
  let pair : Fin 32 := ⟨i / 2, by omega⟩
  simp only [QueryCosine.evaluate]
  rw [dense_at rows "candidate_vcos_2" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have index := first_angle_address i inside
  rw [index, input pair, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.cos_at_origin rest none)

theorem query_cosine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "candidate_vcos_2" 64 (fun _ => fp one32)) :
    MemoryAs (QueryCosineCast.evaluate (primitive rest) rows s).val "candidate_vto_copy_24" 64 (fun _ => bf one16) := by
  intro i inside
  simp only [QueryCosineCast.evaluate]
  rw [dense_at rows "candidate_vto_copy_24" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_row_index i inside, input i inside, read_fp]
  rfl

#axiomsClean query_cosine
#axiomsClean query_cosine_cast

theorem query_sine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    MemoryAs (QuerySine.evaluate (primitive rest) rows s).val "candidate_vsin_2" 64 (fun _ => fp zero32) := by
  intro i inside
  let pair : Fin 32 := ⟨i / 2, by omega⟩
  simp only [QuerySine.evaluate]
  rw [dense_at rows "candidate_vsin_2" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have index := first_angle_address i inside
  rw [index, input pair, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.sin_at_origin rest none)

theorem query_sine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "candidate_vsin_2" 64 (fun _ => fp zero32)) :
    MemoryAs (QuerySineCast.evaluate (primitive rest) rows s).val "candidate_vto_copy_25" 64 (fun _ => bf plus16) := by
  intro i inside
  simp only [QuerySineCast.evaluate]
  rw [dense_at rows "candidate_vto_copy_25" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_row_index i inside, input i inside, read_fp]
  exact TrigPrecision.narrow_zero (primitive rest)

#axiomsClean query_sine
#axiomsClean query_sine_cast

theorem key_cosine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    MemoryAs (KeyCosine.evaluate (primitive rest) rows s).val "candidate_vcos_3" 64 (fun _ => fp one32) := by
  intro i inside
  let pair : Fin 32 := ⟨i / 2, by omega⟩
  simp only [KeyCosine.evaluate]
  rw [dense_at rows "candidate_vcos_3" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have index := first_angle_address i inside
  rw [index, input pair, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.cos_at_origin rest none)

theorem key_cosine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "candidate_vcos_3" 64 (fun _ => fp one32)) :
    MemoryAs (KeyCosineCast.evaluate (primitive rest) rows s).val "candidate_vto_copy_26" 64 (fun _ => bf one16) := by
  intro i inside
  simp only [KeyCosineCast.evaluate]
  rw [dense_at rows "candidate_vto_copy_26" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_row_index i inside, input i inside, read_fp]
  rfl

#axiomsClean key_cosine
#axiomsClean key_cosine_cast

theorem key_sine (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : OriginLanes s "candidate_vmul_18" (fun _ => zero32)) :
    MemoryAs (KeySine.evaluate (primitive rest) rows s).val "candidate_vsin_3" 64 (fun _ => fp zero32) := by
  intro i inside
  let pair : Fin 32 := ⟨i / 2, by omega⟩
  simp only [KeySine.evaluate]
  rw [dense_at rows "candidate_vsin_3" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have index := first_angle_address i inside
  rw [index, input pair, read_fp]
  exact congrArg (Cell.mk .real) (AngleWords.sin_at_origin rest none)

theorem key_sine_cast (rest : Algebra Word) (rows : Nat) (s : State Word) (fit : 64 ≤ rows)
    (input : MemoryAs s "candidate_vsin_3" 64 (fun _ => fp zero32)) :
    MemoryAs (KeySineCast.evaluate (primitive rest) rows s).val "candidate_vto_copy_27" 64 (fun _ => bf plus16) := by
  intro i inside
  simp only [KeySineCast.evaluate]
  rw [dense_at rows "candidate_vto_copy_27" _ _ i (inside.trans_le fit)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [first_row_index i inside, input i inside, read_fp]
  exact TrigPrecision.narrow_zero (primitive rest)

#axiomsClean key_sine
#axiomsClean key_sine_cast

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.TrigReadback
