import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateSegmentLogits

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Softmax

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend withSincos)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width offset)
open CandidateWideScore (area)
open local_mla_fa4_te_rope_absorb_fwd.AngleWords (profile)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

def target : Segment → RegionName
  | .first => "candidate_vsoftmax"
  | .middle => "candidate_vsoftmax_1"
  | .last => "candidate_vsoftmax_2"

private def register : Segment → String
  | .first => "r74"
  | .middle => "r85"
  | .last => "r96"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r74" then []
  else ["_z", "_lane", "_row_values", "_maximum", "_weights", "_total", "_value"].flatMap fun tail =>
    [("r74" ++ tail, stem ++ tail), (stem ++ tail, "r74" ++ tail)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill : RegionName := ScoreMask.Fill.target seg
  let candidate_vsoftmax : RegionName := target seg
  triton {
    r74_z = tl.arange($(rows))
    r74_lane = tl.arange($(width seg))
    r74_row_values = tl.load($(candidate_vmasked_fill) + ((((r74_z[:, None] / $(area seg)) % $(8)) * $(area seg)) + (((r74_z[:, None] / $(width seg)) % $(width seg)) * $(width seg)) + (r74_lane[None, :] % $(width seg))), dtype=tl.float32)
    r74_maximum = tl.max(r74_row_values, axis=1, keep_dims=true)
    r74_weights = tl.exp(r74_row_values - r74_maximum)
    r74_total = tl.sum(r74_weights, axis=1)
    r74_maximum = tl.max(r74_row_values, axis=1)
    r74_value = tl.exp(tl.load($(candidate_vmasked_fill) + ((((r74_z / $(area seg)) % $(8)) * $(area seg)) + (((r74_z / $(width seg)) % $(width seg)) * $(width seg)) + (r74_z % $(width seg))), dtype=tl.float32) - r74_maximum) / r74_total
    r74_value = r74_value.to(tl.float32)
    r74_value = tl.broadcast_to(r74_value, [$(rows)])
    tl.store($(candidate_vsoftmax) + r74_z, r74_value)
  }

abbrev chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 36)).take 11

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * area seg)).surfaceBody (chunk seg) := by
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

def row (seg : Segment) (i : Nat) : Fin (width seg) :=
  ⟨i / width seg % width seg, Nat.mod_lt _ (by cases seg <;> decide)⟩

def lane (seg : Segment) (i : Nat) : Fin (width seg) :=
  ⟨i % width seg, Nat.mod_lt _ (by cases seg <;> decide)⟩

def probabilityWord (seg : Segment) (i : Nat) : FP.Value .fp32 :=
  SegmentRowWords.probability (row seg i) (lane seg i)

abbrev Probabilities (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * area seg) (fun i => fp (probabilityWord seg i))

private def address (seg : Segment) (i j : Nat) : Nat :=
  i / area seg % 8 * area seg + i / width seg % width seg * width seg + j % width seg

private theorem at_address (seg : Segment) (i : Nat) (j : Fin (width seg)) :
    address seg i j.val < 8 * area seg ∧
      address seg i j.val / width seg % width seg = (row seg i).val ∧
      address seg i j.val % width seg = j.val := by
  have hj := j.isLt
  cases seg <;> simp only [address, width, area, row] at * <;> omega

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : CandidateSegmentLogits.Logits seg s) :
    Probabilities seg (evaluate rest seg (8 * area seg) s).val := by
  intro i live
  let i0 : Fin (8 * area seg) := ⟨i, live⟩
  let logits : Values Word .real [8 * area seg, width seg] := fun p =>
    (s.mem (ScoreMask.Fill.target seg) (address seg p.1.val p.2.1.val)).read .real
  let configured := profile (withSincos rest)
  have read (j : Fin (width seg)) : logits (i0, j, PUnit.unit) =
      store32 (SegmentRowWords.logit (row seg i).val j.val) := by
    have valid := at_address seg i j
    change (s.mem (ScoreMask.Fill.target seg) (address seg i j.val)).read .real = _
    have word := data (address seg i j.val) valid.1
    rw [word, read_fp, valid.2.1, valid.2.2]
  have numericWord := SegmentRowWords.normalized configured (by cases seg <;> decide)
    logits i0 (row seg i) (lane seg i) read
  simp only [evaluate]
  rw [dense_at (8 * area seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  let chosen := (s.mem (ScoreMask.Fill.target seg)
    (i / area seg % 8 * area seg + i / width seg % width seg * width seg + i % width seg)).read .real
  have selected : chosen = store32 (SegmentRowWords.logit (row seg i).val (lane seg i).val) := by
    have same : logits (i0, lane seg i, PUnit.unit) = chosen := by
      dsimp [logits, chosen, i0, lane, address]
      rw [Nat.mod_mod]
    exact same.symm.trans (read (lane seg i))
  change Cell.mk .real (SegmentRowWords.softmaxValue (elementary (witnessRest configured)) logits i0 chosen) = _
  rw [selected, numericWord]
  rfl

attribute [local irreducible] evaluate relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : CandidateSegmentLogits.Logits seg s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Probabilities seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let run := evaluate rest seg (8 * area seg) seed
  have caps : sourceBounds map limits = limits := rfl
  have words := words rest seg seed (source_memory (names := map) rfl data)
  exact ⟨relabel map run.val, (source seg).transfer_trace (backend rest) limits s run.val
    run.property (caps.symm ▸ safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)),
    target_memory (names := map) rfl words⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Softmax
