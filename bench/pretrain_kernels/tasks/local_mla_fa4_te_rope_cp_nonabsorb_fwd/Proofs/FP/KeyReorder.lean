import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.RotaryPrefix
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.Pointwise.Slice348
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.ProjectionWords

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.KeyReorder

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf read_bf model)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_absorb_fwd
open VeriTile.Triton.FP.NonAbsorbWideScore (one16)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotationWords (ZeroMemory)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ReferenceSource (limits)
open ProjectionSource (body machine)
open local_mla_fa4_te_rope_cp_absorb_fwd.CandidatePrefix (next)
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)
open local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish (sortedIndices indices)
open local_mla_fa4_te_rope_cp_absorb_fwd.Positions (width inverse)
open Pointwise.Slice348

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 14500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev output : RegionName := "candidate_vindex_2"
abbrev joined : RegionName := "candidate_vcat_5"
abbrev inputIndex : RegionName := local_mla_fa4_te_rope_cp_absorb_fwd.SortPublish.indices

def Latent (s : State Word) (r : RegionName) : Prop :=
  ∀ i < 40960, i % 320 < 256 → s.mem r i = bf one16

def Rotary (s : State Word) (r : RegionName) : Prop :=
  ∀ i : Fin 64, ∃ sign, s.mem r (256 + i.val) = bf (FP.round .bf16 .ieeeValue 0 sign)

private def code (n : Nat) : ComputeKernel :=
  let indices := inputIndex
  let packed := joined
  let result := output
  triton {
    r68_z = tl.arange($(n))
    r68_value = tl.load($(packed) + (((tl.load($(indices) + ((r68_z / $(320)) % $(128)), dtype=tl.int64) % $(128)) * $(320)) + (r68_z % $(320))), dtype=tl.bfloat16)
    r68_value = r68_value.to(tl.bfloat16)
    r68_value = tl.broadcast_to(r68_value, [$(n)])
    tl.store($(result) + r68_z, r68_value)
  }

private theorem source : (code 40960).surfaceBody = slice body 358 5 := by
  rfl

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
    (row.tmod 128 * 320 + (i : Int) % 320).toNat < 40960 := by
  have hi := Int.tmod_lt_of_pos row (by decide : (0 : Int) < 128)
  have lane := Int.emod_lt_of_pos (i : Int) (by decide : (0 : Int) < 320)
  omega

private theorem safe (M : Algebra Word) (n : Nat) (s : State Word)
    (positions : 128 ≤ limits inputIndex) (read : 40960 ≤ limits joined)
    (write : n ≤ limits output) :
    Safety.traceSafeList M limits (code n).surfaceBody s := by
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
        (read_address ((s.mem inputIndex (i.val / 320 % 128)).read .int) i.val).trans_le read

private theorem cast_latent (rest : Algebra Word) :
    (machine rest).cast none .bf16 .bf16 (store16 one16) =
      store16 one16 := rfl

private theorem cast_zero (rest : Algebra Word) (sign : Bool) :
    (machine rest).cast none .bf16 .bf16 (store16 (FP.round .bf16 .ieeeValue 0 sign)) =
      store16 (FP.round .bf16 .ieeeValue 0 sign) := by
  cases sign <;> rfl

private theorem join_latent (rest : Algebra Word) (n : Nat) (s : State Word)
    (length : 40960 ≤ n) (data : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16)) :
    Latent (At353.evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
      (NormalizationWords.withKeyWidth rest)) n s).val joined := by
  intro i hi lane
  simp only [At353.evaluate]
  erw [dense_at n joined _ _ i (hi.trans_le length)]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, lane]
  let addr := (i / 320 % 128 * 256 + i % 320) / 256 % 128 * 256 + i % 320 % 256
  have bounded : addr < 32768 := by dsimp [addr]; omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vto_copy_23" addr).read .bf16)) = _
  rw [data addr bounded, read_bf, cast_latent]
  rfl

private theorem join_rotary (rest : Algebra Word) (n : Nat) (s : State Word)
    (length : 40960 ≤ n) (zeros : ZeroMemory s "candidate_vadd_7" 64) :
    Rotary (At353.evaluate (local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
      (NormalizationWords.withKeyWidth rest)) n s).val joined := by
  intro i
  obtain ⟨sign, zeroAt⟩ := zeros i.val i.isLt
  refine ⟨sign, ?_⟩
  have fits := i.isLt
  have index : 256 + i.val < n := by omega
  have row : (256 + i.val) / 320 % 128 = 0 := by omega
  have col : (256 + i.val) % 320 = 256 + i.val := by omega
  simp only [At353.evaluate]
  erw [dense_at n joined _ _ (256 + i.val) index]
  simp [bop, numeric, numericLt, natLt, Broadcast.leftIndex, Broadcast.rightIndex, integralMod, integralFloorDiv,
    ofFloat, toFloat, row, col, Nat.mod_eq_of_lt fits, Nat.not_lt.mpr (show 256 ≤ 256 + i.val by omega),
    zeroAt, read_bf, cast_zero]
  have addr : i.val / 64 % 128 * 64 + i.val = i.val := by omega
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem "candidate_vadd_7" (i.val / 64 % 128 * 64 + i.val)).read .bf16)) = _
  rw [addr, zeroAt, read_bf]
  exact congrArg (Cell.mk .bf16) (cast_zero rest sign)

private theorem shuffle_address (i : Nat) (row : Fin width) (a : row.val = i / 320 % 128) :
    ((Int.ofNat (inverse row).val).tmod 128 * 320 + (i : Int) % 320).toNat =
      (inverse row).val * 320 + i % 320 := by
  have fits : (inverse row).val < 128 := (inverse row).isLt
  change ((((inverse row).val : Int).tmod 128) * 320 + (i : Int) % 320).toNat = _
  rw [Int.tmod_eq_of_lt (by omega) (by omega)]
  omega

private theorem shuffled_latent (rest : Algebra Word) (s : State Word) (indices : sortedIndices s)
    (input : Latent s joined) : Latent (evaluate (machine rest) 40960 s).val output := by
  intro i hi lane
  let row : Fin width := ⟨i / 320 % 128, Nat.mod_lt _ (by decide)⟩
  have fits : (inverse row).val < 128 := (inverse row).isLt
  have bound : (inverse row).val * 320 + i % 320 < 40960 := by omega
  have stillLatent : ((inverse row).val * 320 + i % 320) % 320 < 256 := by omega
  simp only [evaluate]
  erw [dense_at 40960 output _ _ i hi]
  simp only [bop, numericLt, Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape,
    integralMod, integralFloorDiv, ofFloat, toFloat, signed_remainder]
  change Cell.mk .bf16 ((machine rest).cast none .bf16 .bf16
    ((s.mem joined (((s.mem inputIndex row.val).read .int).tmod 128 * 320 + (i : Int) % 320).toNat).read .bf16)) = _
  rw [indices row, Cell.read_same, shuffle_address i row rfl, input _ bound stillLatent, read_bf, cast_latent]
  rfl

private theorem shuffled_rotary (rest : Algebra Word) (s : State Word) (indices : sortedIndices s)
    (input : Rotary s joined) : Rotary (evaluate (machine rest) 40960 s).val output := by
  intro i
  obtain ⟨sign, inputWord⟩ := input i
  refine ⟨sign, ?_⟩
  have fits := i.isLt
  have inside : 256 + i.val < 40960 := by omega
  have row : (0 : Fin width).val = (256 + i.val) / 320 % 128 := by
    change 0 = (256 + i.val) / 320 % 128
    omega
  have col : (256 + i.val) % 320 = 256 + i.val := by omega
  have first : (inverse (0 : Fin width)).val = 0 := by decide +kernel
  simp only [evaluate]
  erw [dense_at 40960 output _ _ (256 + i.val) inside]
  simp only [bop, numericLt, Broadcast.leftIndex, Broadcast.rightIndex, IntegerExpr.sameShape,
    integralMod, integralFloorDiv, ofFloat, toFloat, signed_remainder, ← row]
  rw [indices (0 : Fin width), Cell.read_same, shuffle_address _ (0 : Fin width) row, first, col]
  simp [inputWord, read_bf, cast_zero, bf]

theorem execute (rest : Algebra Word) (s : State Word)
    (indices : sortedIndices s)
    (latent : MemoryAs s "candidate_vto_copy_23" 32768 (fun _ => bf one16))
    (rotary : ZeroMemory s "candidate_vadd_7" 64) :
    ∃ t, Trace (machine rest) limits (slice body 353 10) s t ∧
      Latent t output ∧ Rotary t output := by
  let m := local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile.primitive
    (NormalizationWords.withKeyWidth rest)
  let a := (At353.evaluate m 40960 s).val
  let t := evaluate (machine rest) 40960 a
  have initial := At353.evaluate_trace m s
  have indexA : sortedIndices a := fun i =>
    (local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame.preserved (machine rest) inputIndex i.val _
      (by decide +kernel) s a initial.ran).trans (indices i)
  have final := pin
    (show Trace (machine rest) limits (code 40960).surfaceBody a t.val from
      ⟨t.property, safe (machine rest) 40960 a (by decide +kernel)
        (by decide +kernel) (by decide +kernel)⟩)
    (source)
  exact ⟨t.val, next 353 5 5 initial final,
    shuffled_latent rest a indexA (join_latent rest 40960 s (by decide) latent),
    shuffled_rotary rest a indexA (join_rotary rest 40960 s (by decide) rotary)⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.KeyReorder
