import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.ReductionCorrespondence
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.TrigPrecision
import VeriTile.Triton.Float.IdentityExact
import bench.support.FP.PointwiseScratch
import Mathlib.GroupTheory.Perm.List

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricPrecision

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs fp bf model read_fp canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) (input output : RegionName) (narrow : Bool) : ComputeKernel :=
  match narrow with
  | Bool.false => triton {
      r30_z = tl.arange($(rows))
      r30_value = (tl.load($(input) + ((((r30_z / $(64)) % $(128)) * $(64)) + (r30_z % $(64))), dtype=tl.float32) * 1.0)
      r30_value = r30_value.to(tl.float32)
      r30_value = tl.broadcast_to(r30_value, [$(rows)])
      tl.store($(output) + r30_z, r30_value)
    }
  | Bool.true => triton {
      r30_z = tl.arange($(rows))
      r30_value = tl.load($(input) + ((((r30_z / $(64)) % $(128)) * $(64)) + (r30_z % $(64))), dtype=tl.float32)
      r30_value = r30_value.to(tl.bfloat16)
      r30_value = tl.broadcast_to(r30_value, [$(rows)])
      tl.store($(output) + r30_z, r30_value)
    }

def names (stage : Nat) : Renaming :=
  let stem := "r" ++ toString stage
  ⟨(List.formPerm (["r30_z", stem ++ "_z"] : List RegName))
      |>.trans (List.formPerm (["r30_value", stem ++ "_value"] : List RegName)),
    Equiv.refl _⟩

theorem reference_cosine_scale (shifted : Bool) :
    ProgramCorrespondence (names 27) (code 8192 "vcos" "vmul_9" Bool.false).surfaceBody
      ((SourceLayout.referenceBody shifted).drop 132 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem reference_sine_scale (shifted : Bool) :
    ProgramCorrespondence (names 29) (code 8192 "vsin" "vmul_10" Bool.false).surfaceBody
      ((SourceLayout.referenceBody shifted).drop 142 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem reference_sine_cast (shifted : Bool) :
    ProgramCorrespondence (names 31) (code 8192 "vmul_10" "vto_copy_18" Bool.true).surfaceBody
      ((SourceLayout.referenceBody shifted).drop 152 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem candidate_query_cosine (shifted : Bool) :
    ProgramCorrespondence (names 42) (code 8192 "candidate_vcos_2" "candidate_vto_copy_24" Bool.true).surfaceBody
      ((SourceLayout.candidateBody shifted).drop 221 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem candidate_query_sine (shifted : Bool) :
    ProgramCorrespondence (names 44) (code 8192 "candidate_vsin_2" "candidate_vto_copy_25" Bool.true).surfaceBody
      ((SourceLayout.candidateBody shifted).drop 231 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem candidate_key_cosine (shifted : Bool) :
    ProgramCorrespondence (names 52) (code 8192 "candidate_vcos_3" "candidate_vto_copy_26" Bool.true).surfaceBody
      ((SourceLayout.candidateBody shifted).drop 271 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

theorem candidate_key_sine (shifted : Bool) :
    ProgramCorrespondence (names 54) (code 8192 "candidate_vsin_3" "candidate_vto_copy_27" Bool.true).surfaceBody
      ((SourceLayout.candidateBody shifted).drop 281 |>.take 5) := by
  cases shifted <;> prove_register_correspondence

def evaluate (M : Algebra Word) (rows : Nat) (input output : RegionName) (narrow : Bool) (s : State Word) :
    {t : State Word // run (model M) (code rows input output narrow).surfaceBody s = some t} := by
  cases narrow <;>
    (refine ⟨?_, ?_⟩
     swap
     simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
       State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
       ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
       Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
     try rfl)

theorem safe (M : Algebra Word) (rows : Nat) (input output : RegionName) (narrow : Bool) (s : State Word)
    (limits : RegionName → Nat) (read : 8192 ≤ limits input) (write : rows ≤ limits output) :
    Safety.traceSafeList (model M) limits (code rows input output narrow).surfaceBody s := by
  cases narrow <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
      ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact Nat.lt_of_lt_of_le (by omega) read

theorem reference_cosine_cast (shifted : Bool) :
    (code 8192 "vmul_9" "vto_copy_17" Bool.true).surfaceBody =
      ((SourceLayout.referenceBody shifted).drop 147).take 5 := by
  cases shifted <;> rfl

theorem frame (M : Algebra Word) (rows : Nat) (input output : RegionName) (narrow : Bool)
    (s : State Word) (r : RegionName) (i : Nat) (outside : r ≠ output) :
    (evaluate M rows input output narrow s).val.mem r i = s.mem r i := by
  cases narrow <;>
    (simp only [evaluate]
     exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows output _ _ r i (Or.inl outside))

open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.TrigPrecision (unit_literal)

theorem scaled (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fits : 64 ≤ rows) (words : Nat → FP.Value .fp32)
    (data : MemoryAs s input 64 (fun i => fp (words i)))
    (finite : ∀ i < 64, (words i).toRat?.isSome = Bool.true) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows input output Bool.false s).val output 64
      (fun i => fp (words i)) := by
  intro i inside
  have address : i / 64 % 128 * 64 + i % 64 = i := by omega
  simp only [evaluate]
  rw [dense_at rows output _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [address, data i inside, read_fp, unit_literal (TrigonometricProfile.primitive rest)]
  exact congrArg fp (FP.IdentityExact.mul_one (words i) (finite i inside))

theorem narrowed (rest : Algebra Word) (rows : Nat) (input output : RegionName) (s : State Word)
    (fits : 64 ≤ rows) (words : Nat → FP.Value .fp32)
    (data : MemoryAs s input 64 (fun i => fp (words i))) :
    MemoryAs (evaluate (TrigonometricProfile.primitive rest) rows input output Bool.true s).val output 64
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

#axiomsClean reference_cosine_scale
#axiomsClean reference_sine_scale
#axiomsClean reference_sine_cast
#axiomsClean candidate_query_cosine
#axiomsClean candidate_query_sine
#axiomsClean candidate_key_cosine
#axiomsClean candidate_key_sine
#axiomsClean reference_cosine_cast
#axiomsClean evaluate
#axiomsClean safe
#axiomsClean frame
#axiomsClean scaled
#axiomsClean narrowed

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricPrecision
