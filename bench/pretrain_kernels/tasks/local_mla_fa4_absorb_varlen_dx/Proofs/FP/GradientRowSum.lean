import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_varlen_dx.Proofs.FP.GradientPoint.OuterProduct

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientRowSum

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width)
open CandidateScoreWiden (backwardOffset)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := BufferBounds.bounds

def target : Segment → RegionName
  | .first => "candidate_vsum_1"
  | .middle => "candidate_vsum_2"
  | .last => "candidate_vsum_3"

private def register : Segment → String
  | .first => "r119"
  | .middle => "r145"
  | .last => "r171"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r119" then []
  else ["_z", "_lane", "_value"].flatMap fun tail =>
    [("r119" ++ tail, stem ++ tail), (stem ++ tail, "r119" ++ tail)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let input := GradientPoint.OuterProduct.target seg
  let out := target seg
  triton {
    r119_z = tl.arange($(rows))
    r119_lane = tl.arange($(128))
    r119_value = tl.sum(tl.load($(input) + ((((r119_z[:, None] / $(width seg)) % $(8)) * $(width seg * 128)) + ((r119_z[:, None] % $(width seg)) * $(128)) + r119_lane[None, :]), dtype=tl.float32), axis=1)
    r119_value = r119_value.to(tl.float32)
    r119_value = tl.broadcast_to(r119_value, [$(rows)])
    tl.store($(out) + r119_z, r119_value)
  }

abbrev chunk (seg : Segment) := (Kernels.candidate.surfaceBody.drop (backwardOffset seg + 66)).take 6

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * width seg)).surfaceBody (chunk seg) := by
  cases seg <;> prove_gradient_correspondence

private def evaluate (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code seg rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (rest : Algebra Word) (seg : Segment) (rows : Nat) (s : State Word)
    (fit : rows ≤ limits (target seg)) :
    Safety.traceSafeList (backend rest) limits (code seg rows).surfaceBody s := by
  have cap : 8 * (width seg * 128) ≤ limits (GradientPoint.OuterProduct.target seg) := by cases seg <;> decide +kernel
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    sum_fp32, sum_real, max_fp32, max_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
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
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width] at * <;> omega) cap

abbrev Output (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * width seg) (fun _ => fp zero32)

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : GradientPoint.OuterProduct.Output seg s) :
    Output seg (evaluate rest seg (8 * width seg) s).val := by
  intro i live
  simp only [evaluate]
  rw [dense_at (8 * width seg) (target seg) _ _ i live]
  let f (j : Fin 128) : FP.Value .fp32 :=
    ((s.mem (GradientPoint.OuterProduct.target seg)
      (i / width seg % 8 * (width seg * 128) + i % width seg * 128 + j.val)).read .real).f32
  have allZero (j : Fin 128) : f j = zero32 := by
    have hj := j.isLt
    have fit : i / width seg % 8 * (width seg * 128) + i % width seg * 128 + j.val <
        8 * (width seg * 128) := by
      cases seg <;> simp only [width] <;> omega
    simp only [f, data _ fit, read_fp, store32]
  have sum := GradientZeroWords.zero_sum f (fun j => ⟨Bool.false, allZero j⟩)
  change fp ((List.finRange 128).foldl (fun acc j => FP.add .ieeeValue acc (f j)) zero32) = _
  rw [sum]

attribute [local irreducible] evaluate relabel Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : GradientPoint.OuterProduct.Output seg s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Output seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let run := evaluate rest seg (8 * width seg) seed
  have caps : sourceBounds map limits = limits := rfl
  have observed := words rest seg seed (source_memory (names := map) rfl data)
  exact ⟨relabel map run.val, (source seg).transfer_trace (backend rest) limits s run.val
    run.property (caps.symm ▸ safe rest seg (8 * width seg) seed (by cases seg <;> decide +kernel)),
    target_memory (names := map) rfl observed⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_varlen_dx.GradientRowSum
