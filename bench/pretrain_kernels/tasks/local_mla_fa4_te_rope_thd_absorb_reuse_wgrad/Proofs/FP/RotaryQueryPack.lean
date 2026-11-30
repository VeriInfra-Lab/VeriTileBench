import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.Proofs.FP.ForwardLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardPacks
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_sink_fwd.Proofs.FP.TraceTransfer
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.ForwardScoreWords
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_reuse_varlen_dx.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateScoreWiden
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.CandidateAbsorbedQuery
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dx.Proofs.FP.GradientCorrespondence

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.RotaryQueryPack

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (MemoryAs bf fp read_bf canonical_fp32_load)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_te_rope_thd_absorb_fwd.ZeroWords (IsZero widen)
open local_mla_fa4_te_rope_thd_absorb_fwd.CandidateAbsorbedQuery (outputWord)
open local_mla_fa4_absorb_varlen_dx.CandidateScoreWiden (Segment width start)
open local_mla_fa4_absorb_fwd.ScoreWitness (keyLatent)

open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks (size capacity origin target Input Packed sourceOffset)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_absorb_reuse_varlen_dx.BufferBounds.bounds

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  match seg with
  | .first => ForwardLayout.stage324 rows
  | .middle => ForwardLayout.stage418 rows
  | .last => ForwardLayout.stage512 rows

abbrev chunk (seg : Segment) := (ForwardLayout.donor.drop (sourceOffset seg .rotaryQuery)).take 5

private theorem source (seg : Segment) :
    (code seg (size seg .rotaryQuery)).surfaceBody = chunk seg := by
  cases seg <;> rfl

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  cases seg
  all_goals
    refine ⟨?_, ?_⟩
    swap
    simp [code, ForwardLayout.stage324, ForwardLayout.stage418, ForwardLayout.stage512, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
      evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
      Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat]
    try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (out : rows ≤ limits (target seg .rotaryQuery)) (input : capacity .rotaryQuery ≤ limits (origin .rotaryQuery)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  cases seg
  all_goals
    simp [code, ForwardLayout.stage324, ForwardLayout.stage418, ForwardLayout.stage512, capacity, ComputeKernel.surfaceBody, run, step, evalExpr,
      evalComputeOp, evalOp_unfold, State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt,
      bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
      TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
      TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
      Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    have active := i.isLt
    first
    | exact active.trans_le out
    | apply Nat.lt_of_lt_of_le _ input
      simp only [capacity, local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks.heads, local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks.lanes]
      omega


private def address (seg : Segment) (i : Nat) : Nat :=
  i / 64 % width seg * 512 + i / (width seg * 64) % 8 * 64 + i % 64 + start seg * 512

private theorem words (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : size seg .rotaryQuery ≤ rows) (data : Input .rotaryQuery s) :
    Packed seg .rotaryQuery (evaluate rest seg rows s).val := by
  intro i live
  have valid : address seg i < capacity .rotaryQuery := by
    cases seg <;> simp only [address, capacity, width, start, local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks.heads,
      local_mla_fa4_absorb_reuse_varlen_dx.ForwardPacks.lanes] <;> omega
  obtain ⟨v, cell, word⟩ := data _ valid
  refine ⟨FP.cast .fp32 .ieeeValue v, ?_, widen word⟩
  cases seg
  all_goals
    simp only [evaluate, target]
    first
    | rw [dense_at rows "candidate_vto_copy_22" _ _ i (live.trans_le fit)]
    | rw [dense_at rows "candidate_vto_copy_27" _ _ i (live.trans_le fit)]
    | rw [dense_at rows "candidate_vto_copy_32" _ _ i (live.trans_le fit)]
    simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
      integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, numericLe, ofFloat, toFloat,
      Fin.val_mk, canonical_fp32_load]
    simp [address, width, start, origin] at cell
    rw [cell, read_bf]
    rfl

attribute [local irreducible] evaluate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Input .rotaryQuery s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Packed seg .rotaryQuery t := by
  let final := evaluate rest seg (size seg .rotaryQuery) s
  exact ⟨final.val, pin
    ⟨final.property, safe rest seg _ s (by cases seg <;> decide +kernel) (by decide +kernel)⟩
    (source seg), words rest seg _ s (Nat.le_refl _) data⟩

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_reuse_wgrad.RotaryQueryPack
