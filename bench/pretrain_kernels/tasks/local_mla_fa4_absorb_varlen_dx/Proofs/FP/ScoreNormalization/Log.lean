import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.CandidateSegmentLogits

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Log

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width offset)
open CandidateWideScore (area)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

def target : Segment → RegionName
  | .first => "candidate_vlogsumexp_3"
  | .middle => "candidate_vlogsumexp_4"
  | .last => "candidate_vlogsumexp_5"

private def register : Segment → String
  | .first => "r78"
  | .middle => "r90"
  | .last => "r102"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r78" then []
  else ["_z", "_lane", "_row_values", "_maximum", "_weights", "_total", "_value"].flatMap fun tail =>
    [("r78" ++ tail, stem ++ tail), (stem ++ tail, "r78" ++ tail)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_3 : RegionName := ScoreMask.Fill.target seg
  let candidate_vlogsumexp_3 : RegionName := target seg
  triton {
    r78_z = tl.arange($(rows))
    r78_lane = tl.arange($(width seg))
    r78_row_values = tl.load($(candidate_vmasked_fill_3) + ((((r78_z[:, None] / $(width seg)) % $(8)) * $(area seg)) + ((r78_z[:, None] % $(width seg)) * $(width seg)) + (r78_lane[None, :] % $(width seg))), dtype=tl.float32)
    r78_maximum = tl.max(r78_row_values, axis=1, keep_dims=true)
    r78_weights = tl.exp(r78_row_values - r78_maximum)
    r78_total = tl.sum(r78_weights, axis=1)
    r78_maximum = tl.max(r78_row_values, axis=1)
    r78_value = r78_maximum + tl.log(r78_total)
    r78_value = r78_value.to(tl.float32)
    r78_value = tl.broadcast_to(r78_value, [$(rows)])
    tl.store($(candidate_vlogsumexp_3) + r78_z, r78_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (offset seg + 56)).take 11

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  have widthPositive : 0 < width seg := by cases seg <;> decide
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    sum_fp32, sum_real, max_fp32, max_real, widthPositive]
  try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (target seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  have widthPositive : 0 < width seg := by cases seg <;> decide
  have cap : 8 * area seg ≤ limits (ScoreMask.Fill.target seg) := by cases seg <;> decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    sum_fp32, sum_real, max_fp32, max_real, widthPositive, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | exact hi.trans_le fit
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) cap

def Logarithms (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * width seg) (fun _ => fp FP.NonAbsorbWideScore.scaledScore)

private def address (seg : Segment) (i j : Nat) : Nat :=
  i / width seg % 8 * area seg + i % width seg * width seg + j % width seg

private theorem at_address (seg : Segment) (i : Nat) (j : Fin (width seg)) :
    address seg i j.val < 8 * area seg ∧
      address seg i j.val / width seg % width seg = i % width seg ∧
      address seg i j.val % width seg = j.val := by
  have hj := j.isLt
  cases seg <;> simp only [address, width, area] at * <;> omega

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : CandidateSegmentLogits.Logits seg s) :
    Logarithms seg (evaluate (withLog rest) seg (8 * width seg) s).val := by
  intro i live
  let i0 : Fin (8 * width seg) := ⟨i, live⟩
  let row : Fin (width seg) := ⟨i % width seg, Nat.mod_lt _ (by cases seg <;> decide)⟩
  let logits : Values Word .real [8 * width seg, width seg] := fun p =>
    (s.mem (ScoreMask.Fill.target seg) (address seg p.1.val p.2.1.val)).read .real
  have read (j : Fin (width seg)) : logits (i0, j, PUnit.unit) =
      store32 (SegmentRowWords.logit row.val j.val) := by
    have valid := at_address seg i j
    change (s.mem (ScoreMask.Fill.target seg) (address seg i j.val)).read .real = _
    have word := data (address seg i j.val) valid.1
    rw [word, read_fp, valid.2.1, valid.2.2]
  simp only [evaluate]
  rw [dense_at (8 * width seg) (target seg) _ _ i live]
  change Cell.mk .real (SegmentRowWords.logRow rest logits i0) = _
  rw [SegmentRowWords.log_row rest (by cases seg <;> decide) logits i0 row read]
  rfl

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : CandidateSegmentLogits.Logits seg s) :
    ∃ t, Trace (backend (withLog rest)) limits (chunk seg) s t ∧ Logarithms seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let run := evaluate (withLog rest) seg (8 * width seg) seed
  have caps : sourceBounds map limits = limits := rfl
  have words := words rest seg seed (source_memory (names := map) rfl data)
  exact ⟨relabel map run.val, (source seg).transfer_trace (backend (withLog rest)) limits s run.val
    run.property (caps.symm ▸ safe (withLog rest) seg (8 * width seg) seed (by cases seg <;> decide +kernel)),
    target_memory (names := map) rfl words⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.ScoreNormalization.Log
