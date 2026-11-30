import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAnglesRun
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricRun

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullTrigWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_fp canonical_fp32_load witnessRest model)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_absorb_fwd
open local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)

noncomputable section
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

/-- The candidate's table contains 64 position rows and 32 frequencies per row. -/
def angle (shifted : Bool) (row : Fin 64) (lane : Fin 32) : FP.Value .fp32 :=
  let position := FP.round .fp32 .ieeeValue (row.val : Rat)
  let coordinate := if shifted then FP.add .ieeeValue (FP.round .fp32 .ieeeValue 2) position else position
  FP.mul .ieeeValue coordinate (CandidatePosition.frequency lane)

theorem finite : ∀ (shifted : Bool) (row : Fin 64) (lane : Fin 32),
    (angle shifted row lane).toRat?.isSome = Bool.true := by
  decide +kernel

def table (shifted : Bool) (i : Nat) : FP.Value .fp32 :=
  angle shifted ⟨i / 32 % 64, Nat.mod_lt _ (by decide)⟩ ⟨i % 32, Nat.mod_lt _ (by decide)⟩

def index (i : Nat) : Nat :=
  let row := i / 64 % 128
  let start := if row < 48 then 0 else if row < 64 then 48 else 64
  let position := (row - start) % 64
  position * 32 + (position * 64 + i % 64) / 2 % 32

private theorem index_bound (i : Nat) : index i < 2048 := by
  change (i / 64 % 128 - (if i / 64 % 128 < 48 then 0 else if i / 64 % 128 < 64 then 48 else 64)) % 64 * 32 +
    (((i / 64 % 128 - (if i / 64 % 128 < 48 then 0 else if i / 64 % 128 < 64 then 48 else 64)) % 64 * 64 +
      i % 64) / 2) % 32 < 2048
  omega

private theorem unshifted_cell (M : Algebra Word) (rows : Nat) (s : State Word) (i : Nat)
    (live : i < rows) :
    (CandidatePosition.evaluate M rows Bool.false s).val.mem "candidate_vmul_18" i =
      Cell.mk .real ((model M).cast (some .fp32) .real .real
        ((model M).binary (some .fp32) .real .mul
          ((model M).cast (some .fp32) .real .real ((model M).fromNat (some .fp32) (i / 32 % 64)))
          ((s.mem "candidate_vmul_17" (i % 32)).read .real))) := by
  simp only [CandidatePosition.evaluate]
  rw [dense_at rows "candidate_vmul_18" _ _ i live]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]

private theorem fp32_multiply (M : Algebra Word) (p : Option ComputeDType) (a b : FP.Value .fp32) :
    (model M).binary p .real .mul (store32 a) (store32 b) = store32 (FP.mul .ieeeValue a b) := rfl

private theorem unshifted_scalar (M : Algebra Word) (p : Option ComputeDType)
    (row : Nat) (frequency : FP.Value .fp32) (raw : Word)
    (read : raw = store32 frequency)
    (position : (model M).fromNat p row = store32 (FP.round .fp32 .ieeeValue (row : Rat))) :
    (model M).cast p .real .real
      ((model M).binary p .real .mul ((model M).cast p .real .real ((model M).fromNat p row)) raw) =
      store32 (FP.mul .ieeeValue (FP.round .fp32 .ieeeValue (row : Rat)) frequency) := by
  rw [AngleWords.cast_same, AngleWords.cast_same, position, read]
  exact fp32_multiply M p _ _

private theorem unshifted_table (i : Nat) :
    FP.mul .ieeeValue (FP.round .fp32 .ieeeValue ((i / 32 % 64 : Nat) : Rat))
      (CandidatePosition.frequency ⟨i % 32, Nat.mod_lt _ (by decide)⟩) = table Bool.false i := by
  simp only [table, angle, Bool.false_eq_true, if_false]

private theorem angle_words_unshifted (M : Algebra Word) (rows : Nat) (s : State Word)
    (position : ∀ p n, (model M).fromNat p n = store32 (FP.round .fp32 .ieeeValue (n : Rat)))
    (fits : 2048 ≤ rows)
    (input : OriginLanes s "candidate_vmul_17" CandidatePosition.frequency) :
    MemoryAs (CandidatePosition.evaluate M rows Bool.false s).val
      "candidate_vmul_18" 2048 (fun i => fp (table Bool.false i)) := by
  intro i inside
  let lane : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  have word : s.mem "candidate_vmul_17" (i % 32) = fp (CandidatePosition.frequency lane) := input lane
  have read : (s.mem "candidate_vmul_17" (i % 32)).read .real =
      store32 (CandidatePosition.frequency lane) := by rw [word, read_fp]
  have before := unshifted_cell M rows s i (inside.trans_le fits)
  have after := unshifted_scalar M (some .fp32) (i / 32 % 64) (CandidatePosition.frequency lane)
    ((s.mem "candidate_vmul_17" (i % 32)).read .real) read (position _ _)
  exact before.trans ((congrArg (Cell.mk .real) after).trans (congrArg fp (unshifted_table i)))

private theorem angle_words_shifted (M : Algebra Word) (rows : Nat) (s : State Word)
    (position : ∀ p n, (model M).fromNat p n = store32 (FP.round .fp32 .ieeeValue (n : Rat)))
    (two : ∀ p, (model M).literal p .real 2.0 = store32 (FP.round .fp32 .ieeeValue 2))
    (fits : 2048 ≤ rows)
    (input : OriginLanes s "candidate_vmul_17" CandidatePosition.frequency) :
    MemoryAs (CandidatePosition.evaluate M rows Bool.true s).val
      "candidate_vmul_18" 2048 (fun i => fp (table Bool.true i)) := by
  intro i inside
  let lane : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  have w : s.mem "candidate_vmul_17" (i % 32) = fp (CandidatePosition.frequency lane) := input lane
  simp only [CandidatePosition.evaluate]
  rw [dense_at rows "candidate_vmul_18" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [w, read_fp]
  simp only [AngleWords.cast_same, position]
  rw [two]
  change fp (FP.mul .ieeeValue (FP.add .ieeeValue (FP.round .fp32 .ieeeValue 2)
    (FP.round .fp32 .ieeeValue ((i / 32 % 64 : Nat) : Rat)))
    (CandidatePosition.frequency lane)) = fp (table Bool.true i)
  rfl


theorem angle_words (rest : Algebra Word) (rows : Nat) (shifted : Bool) (s : State Word)
    (fits : 2048 ≤ rows) (input : OriginLanes s "candidate_vmul_17" CandidatePosition.frequency) :
    MemoryAs (CandidatePosition.evaluate (TrigonometricProfile.primitive rest) rows shifted s).val
      "candidate_vmul_18" 2048 (fun i => fp (table shifted i)) := by
  cases shifted
  · exact angle_words_unshifted (TrigonometricProfile.primitive rest) rows s (fun _ _ => rfl) fits input
  · exact angle_words_shifted (TrigonometricProfile.primitive rest) rows s (fun _ _ => rfl)
      (AngleWords.literal_two (TrigonometricProfile.withSincos rest)) fits input

theorem gather_words (rest : Algebra Word) (out : RegionName) (s : State Word) (shifted : Bool)
    (input : MemoryAs s "candidate_vmul_18" 2048 (fun i => fp (table shifted i))) :
    MemoryAs (CandidateAngleGather.evaluate (TrigonometricProfile.primitive rest) 8192 out s).val out 8192
      (fun i => fp (table shifted (index i))) := by
  intro i inside
  simp only [CandidateAngleGather.evaluate]
  rw [dense_at 8192 out _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have data := input (index i) (index_bound i)
  split
  · rename_i active
    have addr : index i = i / 64 % 64 * 32 + (i / 64 % 64 * 64 + i % 64) / 2 % 32 := by
      simp only [index, if_pos active, Nat.zero_sub]
      omega
    rw [addr] at data ⊢
    rw [data, read_fp]
    rfl
  · rename_i off
    split
    · rename_i active
      simp only [index, if_neg off, if_pos active] at data ⊢
      rw [data, read_fp]
      rfl
    · rename_i inactive
      simp only [index, if_neg off, if_neg inactive] at data ⊢
      rw [data, read_fp]
      rfl

open TrigonometricStage (Stage ports evaluate word) in
theorem trig_words (rest : Algebra Word) (rows : Nat) (stage : Stage)
    (s : State Word) (fits : 8192 ≤ rows) (angles : Nat → FP.Value .fp32)
    (data : MemoryAs s (ports stage).input 8192 (fun i => fp (angles i))) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows stage s).val (ports stage).output 8192
      (fun i => fp (word stage (angles i))) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  cases stage <;>
    (simp only [evaluate, ports]
     rw [dense_at rows _ _ _ i (inside.trans_le fits)]
     simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
       Fin.val_mk, canonical_fp32_load]
     have cell := data i inside
     simp only [ports] at cell
     rw [address, cell, read_fp]
     first
     | rw [TrigonometricProfile.cosine_read rest] <;> rfl
     | rw [TrigonometricProfile.sine_read rest] <;> rfl)

open TrigonometricPrecision (evaluate) in
theorem narrow_words (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fits : 8192 ≤ rows) (words : Nat → FP.Value .fp32)
    (data : MemoryAs s input 8192 (fun i => fp (words i))) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows input output Bool.true s).val output 8192
      (fun i => bf (FP.cast .bf16 .ieeeValue (words i))) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  simp only [evaluate]
  rw [dense_at rows output _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, data i inside, read_fp]
  exact congrArg (Cell.mk .bf16) (TrigonometricProfile.exact_narrow rest none (words i))

#axiomsClean finite
#axiomsClean angle_words
#axiomsClean gather_words
#axiomsClean trig_words
#axiomsClean narrow_words

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_wgrad.FullTrigWords
