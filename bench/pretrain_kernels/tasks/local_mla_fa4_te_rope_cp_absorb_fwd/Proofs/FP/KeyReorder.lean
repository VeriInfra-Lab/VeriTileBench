import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.RotaryTransport
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.Pointwise.Slice328

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.KeyReorder

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_fwd
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (slice limits)
open ProjectionSource (body machine)
open CandidatePrefix (next)
open BuildPositions (signed_remainder)
open SortPublish (sortedIndices)
open Positions (width inverse)
open Pointwise.Slice328

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev output : RegionName := "candidate_vindex_2"
abbrev joined : RegionName := "candidate_vcat_5"
abbrev inputIndex : RegionName := SortPublish.indices

def Latent (s : State Word) (r : RegionName) : Prop :=
  ∀ i < 73728, i % 576 < 512 → s.mem r i = bf ScoreWitness.keyLatent

def Rotary (s : State Word) (r : RegionName) : Prop :=
  ∀ i : Fin 64, ∃ sign, s.mem r (512 + i.val) = bf (FP.round .bf16 .ieeeValue 0 sign)

private def code (n : Nat) : ComputeKernel :=
  let indices := inputIndex
  let packed := joined
  let result := output
  triton {
    r68_z = tl.arange($(n))
    r68_value = tl.load($(packed) + (((tl.load($(indices) + ((r68_z / $(576)) % $(128)), dtype=tl.int64) % $(128)) * $(576)) + (r68_z % $(576))), dtype=tl.bfloat16)
    r68_value = r68_value.to(tl.bfloat16)
    r68_value = tl.broadcast_to(r68_value, [$(n)])
    tl.store($(result) + r68_z, r68_value)
  }

private theorem source (reuse : Bool) : (code 73728).surfaceBody = slice (body reuse) 358 5 := by
  cases reuse <;> rfl

private def evaluate (M : Algebra Word) (n : Nat) (s : State Word) :
    {t : State Word // run M (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex, Option.map, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat]
  try rfl

private theorem read_address (row : Int) (i : Nat) :
    (row.tmod 128 * 576 + (i : Int) % 576).toNat < 73728 := by
  have hi := Int.tmod_lt_of_pos row (by decide : (0 : Int) < 128)
  have lane := Int.emod_lt_of_pos (i : Int) (by decide : (0 : Int) < 576)
  omega

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word) (reuse : Bool)
    (positions : 128 ≤ limits reuse inputIndex) (read : 73728 ≤ limits reuse joined)
    (write : n ≤ limits reuse output) :
    Safety.traceSafeList M (limits reuse) (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, IntegerExpr.sameShape, TileShape.dropInsertedIndex, Option.map, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, ofFloat, toFloat, Safety.traceSafeList,
    Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress,
    Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le write
    | exact (Nat.mod_lt _ (by decide : 0 < 128)).trans_le positions
    | simpa only [signed_remainder] using
        (read_address ((s.mem inputIndex (i.val / 576 % 128)).read .int) i.val).trans_le read

private theorem cast_latent (rest : Algebra Word) :
    (machine rest).cast none .bf16 .bf16 (store16 ScoreWitness.keyLatent) =
      store16 ScoreWitness.keyLatent := rfl

private theorem cast_zero (rest : Algebra Word) (sign : Bool) :
    (machine rest).cast none .bf16 .bf16 (store16 (FP.round .bf16 .ieeeValue 0 sign)) =
      store16 (FP.round .bf16 .ieeeValue 0 sign) := by
  cases sign <;> rfl

private theorem join_latent (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (length : 73728 ≤ n) (data : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent)) :
    Latent (At353.evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
      (NormalizationWords.withKeyWidth rest)) n reuse s).val joined := by
  intro i hi lane
  simp only [At353.evaluate]
  erw [dense_at n joined _ _ i (hi.trans_le length)]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, lane]
  let addr := (i / 576 % 128 * 512 + i % 576) / 512 % 128 * 512 + i % 576 % 512
  have bounded : addr < 65536 := by dsimp [addr]; omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vto_copy_23" addr).read .bf16)) = _
  rw [data addr bounded, read_bf, cast_latent]
  rfl

private theorem join_rotary (rest : Algebra Word) (n : Nat) (reuse : Bool) (s : State Word)
    (length : 73728 ≤ n) (zeros : ZeroMemory s "candidate_vadd_7" 64) :
    Rotary (At353.evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
      (NormalizationWords.withKeyWidth rest)) n reuse s).val joined := by
  intro i
  obtain ⟨sign, zeroAt⟩ := zeros i.val i.isLt
  refine ⟨sign, ?_⟩
  have fits := i.isLt
  have index : 512 + i.val < n := by omega
  have row : (512 + i.val) / 576 % 128 = 0 := by omega
  have col : (512 + i.val) % 576 = 512 + i.val := by omega
  simp only [At353.evaluate]
  erw [dense_at n joined _ _ (512 + i.val) index]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, row, col, Nat.mod_eq_of_lt fits, Nat.not_lt.mpr (show 512 ≤ 512 + i.val by omega),
    zeroAt, read_bf, cast_zero]
  have addr : i.val / 64 % 128 * 64 + i.val = i.val := by omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vadd_7" (i.val / 64 % 128 * 64 + i.val)).read .bf16)) = _
  rw [addr, zeroAt, read_bf]
  exact congrArg (Cell.mk .bf16) (cast_zero rest sign)

private theorem shuffle_address (i : Nat) (row : Fin width) (a : row.val = i / 576 % 128) :
    ((Int.ofNat (inverse row).val).tmod 128 * 576 + (i : Int) % 576).toNat =
      (inverse row).val * 576 + i % 576 := by
  have fits : (inverse row).val < 128 := (inverse row).isLt
  change ((((inverse row).val : Int).tmod 128) * 576 + (i : Int) % 576).toNat = _
  rw [Int.tmod_eq_of_lt (by omega) (by omega)]
  omega

private theorem shuffled_latent (rest : Algebra Word) (s : State Word) (indices : sortedIndices s)
    (input : Latent s joined) : Latent (evaluate (machine rest) 73728 s).val output := by
  intro i hi lane
  let row : Fin width := ⟨i / 576 % 128, Nat.mod_lt _ (by decide)⟩
  have fits : (inverse row).val < 128 := (inverse row).isLt
  have bound : (inverse row).val * 576 + i % 576 < 73728 := by omega
  have stillLatent : ((inverse row).val * 576 + i % 576) % 576 < 512 := by omega
  simp only [evaluate]
  erw [dense_at 73728 output _ _ i hi]
  simp only [bop, numericLt, Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape,
    integralMod, integralFloorDiv, ofFloat, toFloat, signed_remainder]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem joined (((s.mem inputIndex row.val).read .int).tmod 128 * 576 + (i : Int) % 576).toNat).read .bf16)) = _
  rw [indices row, Cell.read_same, shuffle_address i row rfl, input _ bound stillLatent, read_bf, cast_latent]
  rfl

private theorem shuffled_rotary (rest : Algebra Word) (s : State Word) (indices : sortedIndices s)
    (input : Rotary s joined) : Rotary (evaluate (machine rest) 73728 s).val output := by
  intro i
  obtain ⟨sign, inputWord⟩ := input i
  refine ⟨sign, ?_⟩
  have fits := i.isLt
  have inside : 512 + i.val < 73728 := by omega
  have row : (0 : Fin width).val = (512 + i.val) / 576 % 128 := by
    change 0 = (512 + i.val) / 576 % 128
    omega
  have col : (512 + i.val) % 576 = 512 + i.val := by omega
  have first : (inverse (0 : Fin width)).val = 0 := by decide +kernel
  simp only [evaluate]
  erw [dense_at 73728 output _ _ (512 + i.val) inside]
  simp only [bop, numericLt, Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape,
    integralMod, integralFloorDiv, ofFloat, toFloat, signed_remainder, ← row]
  rw [indices (0 : Fin width), Cell.read_same, shuffle_address _ (0 : Fin width) row, first, col]
  simp [inputWord, read_bf, cast_zero, bf]

theorem execute (rest : Algebra Word) (reuse : Bool) (s : State Word)
    (indices : sortedIndices s)
    (latent : MemoryAs s "candidate_vto_copy_23" 65536 (fun _ => bf ScoreWitness.keyLatent))
    (rotary : ZeroMemory s "candidate_vadd_7" 64) :
    ∃ t, Trace (machine rest) (limits reuse) (slice (body reuse) 353 10) s t ∧
      Latent t output ∧ Rotary t output := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
    (NormalizationWords.withKeyWidth rest)
  let a := (At353.evaluate m 73728 reuse s).val
  let t := evaluate (machine rest) 73728 a
  have initial := At353.evaluate_trace m reuse s
  have indexA : sortedIndices a := fun i =>
    (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (machine rest) inputIndex i.val _
      (by cases reuse <;> decide +kernel) s a initial.ran).trans (indices i)
  have final := pin
    (show Trace (machine rest) (limits reuse) (code 73728).surfaceBody a t.val from
      ⟨t.property, safe (machine rest) 73728 a reuse (by cases reuse <;> decide +kernel)
        (by cases reuse <;> decide +kernel) (by cases reuse <;> decide +kernel)⟩)
    (source reuse)
  exact ⟨t.val, next 353 5 5 initial final,
    shuffled_latent rest a indexA (join_latent rest 73728 reuse s (by decide) latent),
    shuffled_rotary rest a indexA (join_rotary rest 73728 reuse s (by decide) rotary)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_absorb_fwd.KeyReorder
