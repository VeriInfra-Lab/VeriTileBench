import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RotaryTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Frequency
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice268
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice298

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32 store16)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf read_fp model canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.CandidateAngles (OriginLanes)
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.AngleWords (literal_two)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)
open local_mla_fa4_absorb_fwd.NormalizationWords (withKeyWidth)
open local_mla_fa4_te_rope_thd_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAnglesRun (firstRow)
open ReferenceSource (slice limits)
open ProjectionSource (machine body)
open CandidatePrefix (next keep)
open BuildPositions (unshiftedAt)
open Pointwise.Frequency
open Pointwise.Slice268
open Pointwise.Slice298

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev base (rest : Algebra Word) :=
  TrigonometricProfile.primitive (withKeyWidth rest)

private def two : FP.Value .fp32 := FP.round .fp32 .ieeeValue 2

abbrev firstAngle := CandidatePosition.firstAngle Bool.true

private theorem fromPosition (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 0 < n) (position : unshiftedAt s) :
    (At248.evaluate (base rest) n reuse s).val.mem "candidate_vto_copy_24" 0 = fp zero32 := by
  have cell := position (0 : Fin 128)
  have zero : BuildPositions.startPosition (Positions.ordinal (0 : Fin 128)).val = 0 := by
    decide +kernel
  rw [zero] at cell
  simp only [At248.evaluate]
  erw [dense_at n "candidate_vto_copy_24" _ _ 0 fits]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load]
  change Cell.mk .real _ = _
  erw [cell, Cell.read_same]
  rfl

private theorem plusTwo (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 0 < n) (position : s.mem "candidate_vto_copy_24" 0 = fp zero32) :
    (At253.evaluate (base rest) n reuse s).val.mem "candidate_vadd_5" 0 = fp two := by
  simp only [At253.evaluate]
  erw [dense_at n "candidate_vadd_5" _ _ 0 fits]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, numeric, canonical_fp32_load, literal_two]
  erw [position, read_fp]
  change fp (FP.add .ieeeValue zero32 two) = fp two
  exact congrArg fp (by decide +kernel)

private theorem frequencyProduct (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (fits : 32 ≤ n) (position : s.mem "candidate_vadd_5" 0 = fp two)
    (coeff : OriginLanes s "candidate_vmul_17" CandidatePosition.frequency) :
    OriginLanes (At258.evaluate (base rest) n reuse s).val "candidate_vmul_18" firstAngle := by
  intro i
  have bound := i.isLt
  have row : i.val / 32 % 128 = 0 := by omega
  have lane : i.val % 32 = i.val := Nat.mod_eq_of_lt bound
  simp only [At258.evaluate]
  erw [dense_at n "candidate_vmul_18" _ _ i.val (bound.trans_le fits)]
  simp only [bop, numeric, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, row, lane]
  erw [position, coeff i, read_fp, read_fp]
  rfl

theorem prepare (rest : Algebra Word) (reuse : Bool) (s : State Word) (pos : unshiftedAt s) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 228 35) s t ∧
      OriginLanes t "candidate_vmul_18" firstAngle := by
  obtain ⟨a, frequencyRun, coeff⟩ := RotaryTransport.Frequency.execute rest reuse s
  have posA : unshiftedAt a := fun i =>
    (preserved (machine rest) BuildPositions.unshifted i.val _ (by cases reuse <;> decide +kernel) s a
       frequencyRun.ran).trans (pos i)
  let m := base rest
  let b := (At248.evaluate m 128 reuse a).val
  let c := (At253.evaluate m 128 reuse b).val
  let t := (At258.evaluate m 4096 reuse c).val
  have rb := At248.evaluate_trace m reuse a
  have rc := At253.evaluate_trace m reuse b
  have rt := At258.evaluate_trace m reuse c
  have first := fromPosition rest 128 reuse a (by decide) posA
  have shifted := plusTwo rest 128 reuse b (by decide) first
  have beforeProduct := next 248 5 5 rb rc
  have cCoeff : OriginLanes c "candidate_vmul_17" CandidatePosition.frequency := fun i =>
    (preserved (machine rest) "candidate_vmul_17" i.val _ (by cases reuse <;> decide +kernel) a c
      beforeProduct.ran).trans (coeff i)
  exact ⟨t, next 228 20 15 frequencyRun (next 248 10 5 beforeProduct rt),
    frequencyProduct rest 4096 reuse c (by decide) shifted cCoeff⟩

private theorem trig_address (i : Nat) (inside : i < 64) :
    i / 64 % 128 * 32 + ((i / 64 % 128 * 64 + i % 64) / 2 % 32) = i / 2 % 32 := by
  omega

private theorem cast_address (i : Nat) (inside : i < 64) :
    i / 64 % 128 * 64 + i % 64 = i := by omega

def cosine (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (TrigonometricProfile.cosine (firstRow Bool.true i))

def sine (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (TrigonometricProfile.sine (firstRow Bool.true i))

theorem cosine_finite (i : Nat) (_ : i < 64) :
    ∃ sign magnitude, (cosine i).decode = .finite sign magnitude := by
  obtain ⟨q, number⟩ := Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles Bool.true ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩)
  exact TrigonometricProfile.cosine_finite (angle := firstRow Bool.true i) number

theorem sine_finite (i : Nat) (_ : i < 64) :
    ∃ sign magnitude, (sine i).decode = .finite sign magnitude := by
  obtain ⟨q, number⟩ := Option.isSome_iff_exists.mp
    (CandidatePosition.finite_angles Bool.true ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩)
  exact TrigonometricProfile.sine_finite (angle := firstRow Bool.true i) number

private theorem queryCosFirst (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    MemoryAs (At263.evaluate (base rest) rows reuse s).val "candidate_vcos_2" 64
      (fun i => fp (TrigonometricProfile.cosine (firstRow Bool.true i))) := by
  intro i hi
  have data := angles ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [At263.evaluate]
  erw [dense_at rows "candidate_vcos_2" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, trig_address i hi]
  erw [data, read_fp, TrigonometricProfile.cosine_read (withKeyWidth rest)]
  rfl

private theorem queryCosNarrow (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (words : MemoryAs s "candidate_vcos_2" 64
      (fun i => fp (TrigonometricProfile.cosine (firstRow Bool.true i)))) :
    MemoryAs (At268.evaluate (base rest) rows reuse s).val "candidate_vto_copy_25" 64
      (fun i => bf (cosine i)) := by
  intro i hi
  simp only [At268.evaluate]
  erw [dense_at rows "candidate_vto_copy_25" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, cast_address i hi]
  erw [words i hi, read_fp, TrigonometricProfile.exact_narrow (withKeyWidth rest)]
  rfl

theorem queryCos (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 263 10) s t ∧
      MemoryAs t "candidate_vto_copy_25" 64 (fun i => bf (cosine i)) := by
  let m := base rest
  let a := (At263.evaluate m 8192 reuse s).val
  let t := (At268.evaluate m 8192 reuse a).val
  have ra := At263.evaluate_trace m reuse s
  have rt := At268.evaluate_trace m reuse a
  exact ⟨t, next 263 5 5 ra rt, queryCosNarrow rest 8192 reuse a (by decide)
    (queryCosFirst rest 8192 reuse s (by decide) angles)⟩

#axiomsClean queryCos

private theorem querySinFirst (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    MemoryAs (At273.evaluate (base rest) rows reuse s).val "candidate_vsin_2" 64
      (fun i => fp (TrigonometricProfile.sine (firstRow Bool.true i))) := by
  intro i hi
  have data := angles ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [At273.evaluate]
  erw [dense_at rows "candidate_vsin_2" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, trig_address i hi]
  erw [data, read_fp, TrigonometricProfile.sine_read (withKeyWidth rest)]
  rfl

private theorem querySinNarrow (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (words : MemoryAs s "candidate_vsin_2" 64
      (fun i => fp (TrigonometricProfile.sine (firstRow Bool.true i)))) :
    MemoryAs (At278.evaluate (base rest) rows reuse s).val "candidate_vto_copy_26" 64
      (fun i => bf (sine i)) := by
  intro i hi
  simp only [At278.evaluate]
  erw [dense_at rows "candidate_vto_copy_26" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, cast_address i hi]
  erw [words i hi, read_fp, TrigonometricProfile.exact_narrow (withKeyWidth rest)]
  rfl

theorem querySin (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 273 10) s t ∧
      MemoryAs t "candidate_vto_copy_26" 64 (fun i => bf (sine i)) := by
  let m := base rest
  let a := (At273.evaluate m 8192 reuse s).val
  let t := (At278.evaluate m 8192 reuse a).val
  have ra := At273.evaluate_trace m reuse s
  have rt := At278.evaluate_trace m reuse a
  exact ⟨t, next 273 5 5 ra rt, querySinNarrow rest 8192 reuse a (by decide)
    (querySinFirst rest 8192 reuse s (by decide) angles)⟩

#axiomsClean querySin

private theorem keyCosFirst (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    MemoryAs (At308.evaluate (base rest) rows reuse s).val "candidate_vcos_3" 64
      (fun i => fp (TrigonometricProfile.cosine (firstRow Bool.true i))) := by
  intro i hi
  have data := angles ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [At308.evaluate]
  erw [dense_at rows "candidate_vcos_3" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, trig_address i hi]
  erw [data, read_fp, TrigonometricProfile.cosine_read (withKeyWidth rest)]
  rfl

private theorem keyCosNarrow (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (words : MemoryAs s "candidate_vcos_3" 64
      (fun i => fp (TrigonometricProfile.cosine (firstRow Bool.true i)))) :
    MemoryAs (At313.evaluate (base rest) rows reuse s).val "candidate_vto_copy_27" 64
      (fun i => bf (cosine i)) := by
  intro i hi
  simp only [At313.evaluate]
  erw [dense_at rows "candidate_vto_copy_27" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, cast_address i hi]
  erw [words i hi, read_fp, TrigonometricProfile.exact_narrow (withKeyWidth rest)]
  rfl

theorem keyCos (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 308 10) s t ∧
      MemoryAs t "candidate_vto_copy_27" 64 (fun i => bf (cosine i)) := by
  let m := base rest
  let a := (At308.evaluate m 8192 reuse s).val
  let t := (At313.evaluate m 8192 reuse a).val
  have ra := At308.evaluate_trace m reuse s
  have rt := At313.evaluate_trace m reuse a
  exact ⟨t, next 308 5 5 ra rt, keyCosNarrow rest 8192 reuse a (by decide)
    (keyCosFirst rest 8192 reuse s (by decide) angles)⟩

#axiomsClean keyCos

private theorem keySinFirst (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    MemoryAs (At318.evaluate (base rest) rows reuse s).val "candidate_vsin_3" 64
      (fun i => fp (TrigonometricProfile.sine (firstRow Bool.true i))) := by
  intro i hi
  have data := angles ⟨(i / 2) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [At318.evaluate]
  erw [dense_at rows "candidate_vsin_3" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, trig_address i hi]
  erw [data, read_fp, TrigonometricProfile.sine_read (withKeyWidth rest)]
  rfl

private theorem keySinNarrow (rest : Algebra Word) (rows : Nat) (reuse : Bool) (s : State Word)
    (fits : 64 ≤ rows) (words : MemoryAs s "candidate_vsin_3" 64
      (fun i => fp (TrigonometricProfile.sine (firstRow Bool.true i)))) :
    MemoryAs (At323.evaluate (base rest) rows reuse s).val "candidate_vto_copy_28" 64
      (fun i => bf (sine i)) := by
  intro i hi
  simp only [At323.evaluate]
  erw [dense_at rows "candidate_vto_copy_28" _ _ i (hi.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, canonical_fp32_load, cast_address i hi]
  erw [words i hi, read_fp, TrigonometricProfile.exact_narrow (withKeyWidth rest)]
  rfl

theorem keySin (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (angles : OriginLanes s "candidate_vmul_18" firstAngle) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 318 10) s t ∧
      MemoryAs t "candidate_vto_copy_28" 64 (fun i => bf (sine i)) := by
  let m := base rest
  let a := (At318.evaluate m 8192 reuse s).val
  let t := (At323.evaluate m 8192 reuse a).val
  have ra := At318.evaluate_trace m reuse s
  have rt := At323.evaluate_trace m reuse a
  exact ⟨t, next 318 5 5 ra rt, keySinNarrow rest 8192 reuse a (by decide)
    (keySinFirst rest 8192 reuse s (by decide) angles)⟩

#axiomsClean keySin

#axiomsClean prepare
#axiomsClean cosine_finite
#axiomsClean sine_finite

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.AngleWords
