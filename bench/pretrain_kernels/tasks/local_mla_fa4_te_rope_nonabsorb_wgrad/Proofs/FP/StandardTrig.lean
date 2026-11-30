import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_nonabsorb_wgrad.Proofs.FP.StandardAngles
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.CandidateTrigCode
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_wgrad.Proofs.FP.ProjectionBoundary
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardTrig

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp model read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_absorb_fwd
open CandidateTrigCode
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_nonabsorb_sink_wgrad.ProjectionBoundary (keep)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev bounds := local_mla_fa4_te_rope_nonabsorb_fwd.BufferBounds.bounds
private abbrev body := local_mla_fa4_te_rope_absorb_fwd.Kernels.candidate.surfaceBody
private abbrev part (i n : Nat) := (body.drop i).take n

def index (i : Nat) : Nat :=
  i / 64 % 128 * 32 + ((i / 64 % 128 * 64 + i % 64) / 2) % 32

private theorem index_fit (i : Nat) : index i < 4096 := by
  unfold index
  omega

private theorem row_index (i : Nat) (inside : i < 8192) : i / 64 % 128 * 64 + i % 64 = i := by
  omega

abbrev angle (i : Nat) := StandardAngles.table (index i)
abbrev cosWord (i : Nat) := FP.cast .bf16 .ieeeValue (cosine (angle i))
abbrev sinWord (i : Nat) := FP.cast .bf16 .ieeeValue (sine (angle i))

theorem cosine_finite (i : Nat) :
    ∃ sign magnitude, (cosWord i).decode = .finite sign magnitude :=
  local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.cosine_finite (StandardAngles.finite (index i)).choose_spec

theorem sine_finite (i : Nat) :
    ∃ sign magnitude, (sinWord i).decode = .finite sign magnitude :=
  local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.sine_finite (StandardAngles.finite (index i)).choose_spec

private theorem query_cosine (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    MemoryAs (QueryCosine.evaluate (primitive rest) 8192 s).val "candidate_vcos_2" 8192
      (fun i => fp (cosine (angle i))) := by
  intro i inside
  simp only [QueryCosine.evaluate]
  rw [dense_at 8192 "candidate_vcos_2" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have read := input (index i) (index_fit i)
  simp only [index] at read
  rw [read, read_fp, AngleWords.cast_same]
  exact congrArg (Cell.mk .real) (cosine_read rest (some .fp32) (angle i))

private theorem query_cosine_cast (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vcos_2" 8192 (fun i => fp (cosine (angle i)))) :
    MemoryAs (QueryCosineCast.evaluate (primitive rest) 8192 s).val "candidate_vto_copy_24" 8192
      (fun i => bf (cosWord i)) := by
  intro i inside
  simp only [QueryCosineCast.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_24" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest _ (cosine (angle i)))

private theorem query_sine (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    MemoryAs (QuerySine.evaluate (primitive rest) 8192 s).val "candidate_vsin_2" 8192
      (fun i => fp (sine (angle i))) := by
  intro i inside
  simp only [QuerySine.evaluate]
  rw [dense_at 8192 "candidate_vsin_2" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have read := input (index i) (index_fit i)
  simp only [index] at read
  rw [read, read_fp, AngleWords.cast_same]
  exact congrArg (Cell.mk .real) (sine_read rest (some .fp32) (angle i))

private theorem query_sine_cast (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vsin_2" 8192 (fun i => fp (sine (angle i)))) :
    MemoryAs (QuerySineCast.evaluate (primitive rest) 8192 s).val "candidate_vto_copy_25" 8192
      (fun i => bf (sinWord i)) := by
  intro i inside
  simp only [QuerySineCast.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_25" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest _ (sine (angle i)))

private theorem query_layout :
    part 211 5 ++ (part 216 5 ++ (part 221 5 ++ part 226 5)) =
      part 211 20 := rfl

attribute [local irreducible] QueryCosine.evaluate QueryCosineCast.evaluate QuerySine.evaluate QuerySineCast.evaluate in
theorem query (rest : Algebra Word) (s : State Word)
    (angles : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    ∃ t, Trace (backend rest) bounds (part 211 20) s t ∧
      MemoryAs t "candidate_vto_copy_24" 8192 (fun i => bf (cosWord i)) ∧
      MemoryAs t "candidate_vto_copy_25" 8192 (fun i => bf (sinWord i)) := by
  let M := primitive rest
  let a := (QueryCosine.evaluate M 8192 s).val
  have r0 := pin (QueryCosine.trace M 8192 s bounds (by decide) (by decide +kernel) (by decide +kernel)) QueryCosine.source
  let b := (QueryCosineCast.evaluate M 8192 a).val
  have r1 := pin (QueryCosineCast.trace M 8192 a bounds (by decide) (by decide +kernel) (by decide +kernel)) QueryCosineCast.source
  let c := (QuerySine.evaluate M 8192 b).val
  have r2 := pin (QuerySine.trace M 8192 b bounds (by decide) (by decide +kernel) (by decide +kernel)) QuerySine.source
  let t := (QuerySineCast.evaluate M 8192 c).val
  have r3 := pin (QuerySineCast.trace M 8192 c bounds (by decide) (by decide +kernel) (by decide +kernel)) QuerySineCast.source
  have cos := query_cosine_cast rest a (query_cosine rest s angles)
  have sin := query_sine_cast rest c
    (query_sine rest b (keep (r0.concat r1) (by decide +kernel) angles))
  exact ⟨t, pin (r0.concat (r1.concat (r2.concat r3))) query_layout,
    keep (r2.concat r3) (by decide +kernel) cos, sin⟩

#axiomsClean query

private theorem key_cosine (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    MemoryAs (KeyCosine.evaluate (primitive rest) 8192 s).val "candidate_vcos_3" 8192
      (fun i => fp (cosine (angle i))) := by
  intro i inside
  simp only [KeyCosine.evaluate]
  rw [dense_at 8192 "candidate_vcos_3" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have read := input (index i) (index_fit i)
  simp only [index] at read
  rw [read, read_fp, AngleWords.cast_same]
  exact congrArg (Cell.mk .real) (cosine_read rest (some .fp32) (angle i))

private theorem key_cosine_cast (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vcos_3" 8192 (fun i => fp (cosine (angle i)))) :
    MemoryAs (KeyCosineCast.evaluate (primitive rest) 8192 s).val "candidate_vto_copy_26" 8192
      (fun i => bf (cosWord i)) := by
  intro i inside
  simp only [KeyCosineCast.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_26" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest _ (cosine (angle i)))

private theorem key_sine (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    MemoryAs (KeySine.evaluate (primitive rest) 8192 s).val "candidate_vsin_3" 8192
      (fun i => fp (sine (angle i))) := by
  intro i inside
  simp only [KeySine.evaluate]
  rw [dense_at 8192 "candidate_vsin_3" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have read := input (index i) (index_fit i)
  simp only [index] at read
  rw [read, read_fp, AngleWords.cast_same]
  exact congrArg (Cell.mk .real) (sine_read rest (some .fp32) (angle i))

private theorem key_sine_cast (rest : Algebra Word) (s : State Word)
    (input : MemoryAs s "candidate_vsin_3" 8192 (fun i => fp (sine (angle i)))) :
    MemoryAs (KeySineCast.evaluate (primitive rest) 8192 s).val "candidate_vto_copy_27" 8192
      (fun i => bf (sinWord i)) := by
  intro i inside
  simp only [KeySineCast.evaluate]
  rw [dense_at 8192 "candidate_vto_copy_27" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [row_index i inside, input i inside, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest _ (sine (angle i)))

private theorem key_layout :
    part 256 5 ++ (part 261 5 ++ (part 266 5 ++ part 271 5)) =
      part 256 20 := rfl

attribute [local irreducible] KeyCosine.evaluate KeyCosineCast.evaluate KeySine.evaluate KeySineCast.evaluate in
theorem key (rest : Algebra Word) (s : State Word)
    (angles : MemoryAs s "candidate_vmul_18" 4096 (fun i => fp (StandardAngles.table i))) :
    ∃ t, Trace (backend rest) bounds (part 256 20) s t ∧
      MemoryAs t "candidate_vto_copy_26" 8192 (fun i => bf (cosWord i)) ∧
      MemoryAs t "candidate_vto_copy_27" 8192 (fun i => bf (sinWord i)) := by
  let M := primitive rest
  let a := (KeyCosine.evaluate M 8192 s).val
  have r0 := pin (KeyCosine.trace M 8192 s bounds (by decide) (by decide +kernel) (by decide +kernel)) KeyCosine.source
  let b := (KeyCosineCast.evaluate M 8192 a).val
  have r1 := pin (KeyCosineCast.trace M 8192 a bounds (by decide) (by decide +kernel) (by decide +kernel)) KeyCosineCast.source
  let c := (KeySine.evaluate M 8192 b).val
  have r2 := pin (KeySine.trace M 8192 b bounds (by decide) (by decide +kernel) (by decide +kernel)) KeySine.source
  let t := (KeySineCast.evaluate M 8192 c).val
  have r3 := pin (KeySineCast.trace M 8192 c bounds (by decide) (by decide +kernel) (by decide +kernel)) KeySineCast.source
  have cos := key_cosine_cast rest a (key_cosine rest s angles)
  have sin := key_sine_cast rest c
    (key_sine rest b (keep (r0.concat r1) (by decide +kernel) angles))
  exact ⟨t, pin (r0.concat (r1.concat (r2.concat r3))) key_layout,
    keep (r2.concat r3) (by decide +kernel) cos, sin⟩

#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_nonabsorb_wgrad.StandardTrig
