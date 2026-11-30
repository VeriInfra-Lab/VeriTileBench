import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RankLoop
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word store16 plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf tokens one16 read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open BuildPositions (signed_remainder)
open ReferenceSource (slice limits)
open RankLoop (dataBuffer inputWords)
open Positions (position ordinal)
open ProjectionSource (body machine)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] TileShape.allIndices Positions.position Positions.ordinal

abbrev target : RegionName := "candidate_vindex_1"

private def code (n : Nat) : ComputeKernel :=
  let positions := dataBuffer
  let input : RegionName := "input0"
  let output := target
  triton {
    r22_z = tl.arange($(n))
    r22_value = tl.load($(input) + (((tl.load($(positions) + ((r22_z / $(512)) % $(128)), dtype=tl.int64) % $(128)) * $(512)) + (r22_z % $(512))), dtype=tl.bfloat16)
    r22_value = r22_value.to(tl.bfloat16)
    r22_value = tl.broadcast_to(r22_value, [$(n)])
    tl.store($(output) + r22_z, r22_value)
  }

private theorem binding (reuse : Bool) : (code 65536).surfaceBody = slice (body reuse) 117 5 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, Option.map, State.scatter_regs,
    integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem input_address (x : Int) (lane : Nat) :
    (x.tmod 128 * 512 + (lane : Int) % 512).toNat < 65536 := by
  have hi := Int.tmod_lt_of_pos x (show (128 : Int) > 0 by decide)
  have lo := Int.emod_nonneg (lane : Int) (show (512 : Int) ≠ 0 by decide)
  have h := Int.emod_lt_of_pos (lane : Int) (show (512 : Int) > 0 by decide)
  omega

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (caps : RegionName → Nat)
    (positions : 128 ≤ caps dataBuffer) (input : 65536 ≤ caps "input0") (output : n ≤ caps target) :
    Safety.traceSafeList M caps (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind, Option.map, State.scatter_regs,
    integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | exact (Nat.mod_lt _ (by decide : 0 < 128)).trans_le positions
    | simpa only [signed_remainder] using (input_address
        ((s.mem dataBuffer (i.val / 512 % 128)).read .int) i.val).trans_le input

private theorem same_token (rest : Algebra Word) (i : Nat) :
    (machine rest).cast none .bf16 .bf16 (store16 (tokens i)) = store16 (tokens i) := by
  by_cases first : i % 512 = 0
  · simp only [tokens, if_pos first]
    rfl
  · simp only [tokens, if_neg first]
    rfl

private theorem words (rest : Algebra Word) (n : Nat) (s : State Word)
    (positions : inputWords s) (input : MemoryAs s "input0" 65536 (fun i => bf (tokens i))) :
    MemoryAs (evaluate (machine rest) n s).val target n (fun i => bf (tokens i)) := by
  intro i inside
  simp only [evaluate]
  rw [dense_read n target _ _ ⟨i, inside⟩]
  let row : Fin 128 := ⟨i / 512 % 128, Nat.mod_lt _ (by decide)⟩
  have cell := positions row
  simp only [integralMod, integralFloorDiv, numeric, bop, Broadcast.leftIndex,
    Broadcast.rightIndex, IntegerExpr.sameShape, ofFloat, toFloat, signed_remainder]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "input0" (((s.mem dataBuffer row.val).read .int).tmod 128 * 512 + (i : Int) % 512).toNat).read .bf16)) = _
  rw [cell, Cell.read_same, input _ (input_address (position row) i), read_bf, same_token]
  have nonnegative : ∀ row : Fin 128, 0 ≤ position row := by
    let truth : ∀ row : Fin 128, 0 ≤ WitnessInput.positions.getD row.val 0 := by decide +kernel
    intro row
    simpa only [Positions.position] using truth row
  rw [Int.tmod_eq_emod_of_nonneg (nonnegative row)]
  congr 1
  unfold tokens
  have nonneg := Int.emod_nonneg (position row) (show (128 : Int) ≠ 0 by decide)
  have h : (((position row % 128) * 512 + (i : Int) % 512).toNat) =
      (position row % 128).toNat * 512 + (i % 512) := by
    omega
  rw [h, Nat.mul_add_mod_self_right, Nat.mod_mod]

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (positions : inputWords s) (input : MemoryAs s "input0" 65536 (fun i => bf (tokens i))) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 117 5) s t ∧
      MemoryAs t target 65536 (fun i => bf (tokens i)) ∧
      ∀ r i, r ≠ target → t.mem r i = s.mem r i := by
  let t := evaluate (machine rest) 65536 s
  have traceSafe := safe (machine rest) 65536 s (limits reuse)
    (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (binding reuse), words rest 65536 s positions input, ?_⟩
  intro r i elsewhere
  simp only [t, evaluate]
  exact dense_frame 65536 target _ _ r i (Or.inl elsewhere)

theorem execute_with_tail (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (positions : inputWords s) (input : MemoryAs s "input0" 65536 (fun i => bf (tokens i)))
    (tail : ∀ i, 65536 ≤ i → s.mem target i = bf (tokens i)) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 117 5) s t ∧
      MemoryAs t target 131072 (fun i => bf (tokens i)) ∧
      ∀ r i, r ≠ target → t.mem r i = s.mem r i := by
  let t := evaluate (machine rest) 65536 s
  have traceSafe := safe (machine rest) 65536 s (limits reuse)
    (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)
  refine ⟨t.val, pin ⟨t.property, traceSafe⟩ (binding reuse), ?_, ?_⟩
  · intro i _
    by_cases inside : i < 65536
    · exact words rest 65536 s positions input i inside
    · have above := Nat.le_of_not_gt inside
      have unchanged : t.val.mem target i = s.mem target i := by
        simp only [t, evaluate]
        exact dense_frame 65536 target _ _ target i (Or.inr above)
      exact unchanged.trans (tail i above)
  · intro r i elsewhere
    simp only [t, evaluate]
    exact dense_frame 65536 target _ _ r i (Or.inl elsewhere)

#axiomsClean execute_with_tail

#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.TokenReorder
