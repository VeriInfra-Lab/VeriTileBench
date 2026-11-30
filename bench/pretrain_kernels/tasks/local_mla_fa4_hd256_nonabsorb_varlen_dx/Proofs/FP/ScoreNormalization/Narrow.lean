import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.CandidateSegmentLogits
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ScoreNormalization.Softmax

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Narrow

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend exact_narrow)
open local_mla_fa4_nonabsorb_sink_fwd.RenamedMemory (source_memory target_memory)
open CandidateScoreWiden (Segment width offset)
open CandidateWideScore (area)

noncomputable section
set_option maxRecDepth 25500
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := local_mla_fa4_hd256_nonabsorb_varlen_fwd.ProjectionPrefix.bounds

def target : Segment → RegionName
  | .first => "candidate_vto_copy_24"
  | .middle => "candidate_vto_copy_27"
  | .last => "candidate_vto_copy_30"

private def register : Segment → String
  | .first => "r75"
  | .middle => "r86"
  | .last => "r97"

private def swaps (seg : Segment) : List (RegName × RegName) :=
  let stem := register seg
  if stem = "r75" then []
  else ["_z", "_value"].flatMap fun tail =>
    [("r75" ++ tail, stem ++ tail), (stem ++ tail, "r75" ++ tail)]

private def names (seg : Segment) : Renaming :=
  ⟨local_mla_fa4_hd256_absorb_wgrad.RenamingTable.equivalence (swaps seg)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel)
      (by cases seg <;> decide +kernel) (by cases seg <;> decide +kernel), Equiv.refl _⟩

private def code (seg : Segment) (rows : Nat) : ComputeKernel :=
  let candidate_vsoftmax : RegionName := Softmax.target seg
  let candidate_vto_copy_24 : RegionName := target seg
  triton {
    r75_z = tl.arange($(rows))
    r75_value = tl.load($(candidate_vsoftmax) + ((((r75_z / $(area seg)) % $(8)) * $(area seg)) + (((r75_z / $(width seg)) % $(width seg)) * $(width seg)) + (r75_z % $(width seg))), dtype=tl.float32)
    r75_value = r75_value.to(tl.bfloat16)
    r75_value = tl.broadcast_to(r75_value, [$(rows)])
    tl.store($(candidate_vto_copy_24) + r75_z, r75_value)
  }

abbrev chunk (seg : Segment) := (local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate.surfaceBody.drop (offset seg + 47)).take 5

private theorem source (seg : Segment) :
    ProgramCorrespondence (names seg) (code seg (8 * area seg)).surfaceBody (chunk seg) := by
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
  have cap : 8 * area seg ≤ limits (Softmax.target seg) := by cases seg <;> decide +kernel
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
    | exact Nat.lt_of_lt_of_le (by cases seg <;> simp only [width, area] at * <;> omega) cap

def narrowedWord (seg : Segment) (i : Nat) : FP.Value .bf16 :=
  FP.cast .bf16 .ieeeValue (Softmax.probabilityWord seg i)

abbrev Weights (seg : Segment) (s : State Word) :=
  MemoryAs s (target seg) (8 * area seg) (fun i => bf (narrowedWord seg i))

private theorem words (rest : Algebra Word) (seg : Segment) (s : State Word)
    (data : Softmax.Probabilities seg s) :
    Weights seg (evaluate rest seg (8 * area seg) s).val := by
  intro i live
  simp only [evaluate]
  rw [dense_at (8 * area seg) (target seg) _ _ i live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat,
    Fin.val_mk, canonical_fp32_load]
  have address : i / area seg % 8 * area seg + i / width seg % width seg * width seg +
      i % width seg = i := by
    cases seg <;> simp only [area, width] at * <;> omega
  rw [address, data i live, read_fp]
  exact congrArg (Cell.mk .bf16) (exact_narrow rest _ _)

attribute [local irreducible] evaluate relabel local_mla_fa4_hd256_nonabsorb_varlen_fwd.Kernels.candidate in
theorem execute (rest : Algebra Word) (seg : Segment) (s : State Word) (data : Softmax.Probabilities seg s) :
    ∃ t, Trace (backend rest) limits (chunk seg) s t ∧ Weights seg t := by
  let map := names seg
  let seed := relabel map.symm s
  let run := evaluate rest seg (8 * area seg) seed
  have caps : sourceBounds map limits = limits := rfl
  have values := words rest seg seed (source_memory (names := map) rfl data)
  exact ⟨relabel map run.val, (source seg).transfer_trace (backend rest) limits s run.val
    run.property (caps.symm ▸ safe rest seg (8 * area seg) seed (by cases seg <;> decide +kernel)),
    target_memory (names := map) rfl values⟩

#axiomsClean source
#axiomsClean safe
#axiomsClean words
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ScoreNormalization.Narrow
