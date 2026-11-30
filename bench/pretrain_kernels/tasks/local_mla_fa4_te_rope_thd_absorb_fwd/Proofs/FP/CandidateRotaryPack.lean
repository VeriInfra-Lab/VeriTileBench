import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateRotationWords
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryPack

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open CandidateRotationWords (ZeroMemory)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

namespace QueryPack

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_5_ptr : RegionName := "candidate_vadd_5"
  let candidate_vto_copy_28_ptr : RegionName := "candidate_vto_copy_28"
  triton {
    r61_z = tl.arange($(rows))
    r61_value = tl.load($(candidate_vadd_5_ptr) + ((((r61_z / $(64)) % $(48)) * $(512)) + (((r61_z / $(3072)) % $(8)) * $(64)) + (r61_z % $(64))), dtype=tl.bfloat16)
    r61_value = r61_value.to(tl.float32)
    r61_value = tl.broadcast_to(r61_value, [$(rows)])
    tl.store($(candidate_vto_copy_28_ptr) + r61_z, r61_value)
  }

theorem source (shifted : Bool) :
    (code 24576).surfaceBody = ((SourceLayout.candidateBody shifted).drop 315).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 24576) (read0 : 65536 ≤ limits "candidate_vadd_5") (out : rows ≤ limits "candidate_vto_copy_28") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 24576) (read0 : 65536 ≤ limits "candidate_vadd_5") (out : rows ≤ limits "candidate_vto_copy_28") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_28" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_28" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end QueryPack

namespace KeyPack

def code (rows : Nat) : ComputeKernel :=
  let candidate_vadd_6_ptr : RegionName := "candidate_vadd_6"
  let candidate_vto_copy_29_ptr : RegionName := "candidate_vto_copy_29"
  triton {
    r62_z = tl.arange($(rows))
    r62_value = tl.load($(candidate_vadd_6_ptr) + ((((r62_z / $(64)) % $(48)) * $(64)) + (r62_z % $(64))), dtype=tl.bfloat16)
    r62_value = r62_value.to(tl.float32)
    r62_value = tl.broadcast_to(r62_value, [$(rows)])
    tl.store($(candidate_vto_copy_29_ptr) + r62_z, r62_value)
  }

theorem source (shifted : Bool) :
    (code 3072).surfaceBody = ((SourceLayout.candidateBody shifted).drop 320).take 5 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (state : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody state = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 3072) (read0 : 8192 ≤ limits "candidate_vadd_6") (out : rows ≤ limits "candidate_vto_copy_29") :
    Safety.traceSafeList (model rest) limits (code rows).surfaceBody state := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    have cell := i.isLt
    first
    | exact cell.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem trace (rest : Algebra Word) (rows : Nat) (state : State Word) (limits : RegionName → Nat)
    (fit : rows ≤ 3072) (read0 : 8192 ≤ limits "candidate_vadd_6") (out : rows ≤ limits "candidate_vto_copy_29") :
    Trace (model rest) limits (code rows).surfaceBody state (evaluate rest rows state).val :=
  ⟨(evaluate rest rows state).property, safe rest rows state limits fit read0 out⟩

theorem frame (rest : Algebra Word) (rows : Nat) (state : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vto_copy_29" ∨ rows ≤ i) :
    (evaluate rest rows state).val.mem r i = state.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vto_copy_29" _ _ r i outside

#axiomsClean source
#axiomsClean trace
#axiomsClean frame

end KeyPack

def QueryOrigin (s : State Word) : Prop :=
  ∀ (head : Fin 8) (lane : Fin 64), ∃ sign : Bool,
    s.mem "candidate_vto_copy_28" (head.val * 3072 + lane.val) = fp (FP.Value.zero .fp32 sign)

def KeyOrigin (s : State Word) : Prop :=
  ∀ lane : Fin 64, ∃ sign : Bool,
    s.mem "candidate_vto_copy_29" lane.val = fp (FP.Value.zero .fp32 sign)

theorem query (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 24576 ≤ rows)
    (input : ZeroMemory s "candidate_vadd_5" 512) :
    QueryOrigin (QueryPack.evaluate M rows s).val := by
  intro g lane
  let i := g.val * 3072 + lane.val
  have groupFit := g.isLt
  have laneFit := lane.isLt
  have inside : i < rows := by
    dsimp [i]
    omega
  have src : i / 64 % 48 * 512 + i / 3072 % 8 * 64 + i % 64 = g.val * 64 + lane.val := by
    dsimp [i]
    omega
  obtain ⟨sign, word⟩ := input (g.val * 64 + lane.val) (by omega)
  obtain ⟨outputSign, result⟩ := ZeroWords.widen (x := FP.Value.zero .bf16 sign) ⟨sign, rfl⟩
  refine ⟨outputSign, ?_⟩
  change (QueryPack.evaluate M rows s).val.mem "candidate_vto_copy_28" i = _
  simp only [QueryPack.evaluate]
  rw [dense_at rows "candidate_vto_copy_28" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [src, word, read_bf]
  exact congrArg fp result

theorem key (M : Algebra Word) (rows : Nat) (s : State Word) (fits : 64 ≤ rows)
    (input : ZeroMemory s "candidate_vadd_6" 64) :
    KeyOrigin (KeyPack.evaluate M rows s).val := by
  intro lane
  let i := lane.val
  have inside : i < 64 := lane.isLt
  have src : i / 64 % 48 * 64 + i % 64 = i := by omega
  obtain ⟨sign, word⟩ := input i inside
  obtain ⟨outputSign, result⟩ := ZeroWords.widen (x := FP.Value.zero .bf16 sign) ⟨sign, rfl⟩
  refine ⟨outputSign, ?_⟩
  change (KeyPack.evaluate M rows s).val.mem "candidate_vto_copy_29" i = _
  simp only [KeyPack.evaluate]
  rw [dense_at rows "candidate_vto_copy_29" _ _ i (inside.trans_le fits)]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  rw [src, word, read_bf]
  exact congrArg fp result

#axiomsClean query
#axiomsClean key

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateRotaryPack
