import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateNorm

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (wide : Bool) (rows lanes : Nat) : ComputeKernel :=
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  match wide with
  | Bool.false => triton {
    r9_z = tl.arange($(rows))
    r9_lane = tl.arange($(lanes))
    r9_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_3_ptr) + ((r9_z[:, None] * $(35904)) + ((r9_lane[None, :] % $(264)) * $(136)) + ((r9_lane[None, :] / $(264)) % $(136))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_3_ptr) + ((r9_z[:, None] * $(35904)) + ((r9_lane[None, :] % $(264)) * $(136)) + ((r9_lane[None, :] / $(264)) % $(136))), dtype=tl.bfloat16), axis=1))
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vlinalg_vector_norm_ptr) + r9_z, r9_value)
    }
  | Bool.true => triton {
    r9_z = tl.arange($(rows))
    r9_lane = tl.arange($(lanes))
    r9_value = tl.sqrt(tl.sum(tl.load($(candidate_vto_copy_3_ptr) + ((r9_z[:, None] * $(35904)) + (((r9_lane[None, :] / $(264)) % $(136)) * $(264)) + (r9_lane[None, :] % $(264))), dtype=tl.bfloat16) * tl.load($(candidate_vto_copy_3_ptr) + ((r9_z[:, None] * $(35904)) + (((r9_lane[None, :] / $(264)) % $(136)) * $(264)) + (r9_lane[None, :] % $(264))), dtype=tl.bfloat16), axis=1))
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(rows)])
    tl.store($(candidate_vlinalg_vector_norm_ptr) + r9_z, r9_value)
    }

theorem narrow_source : (code Bool.false 3 35904).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[9]! := rfl

theorem wide_source : (code Bool.true 3 35904).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[9]! := rfl

def execute (rest : Algebra Word) (wide : Bool) (rows lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code wide rows lanes).surfaceBody s = some t} := by
  cases wide
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      model, ReductionModel.model]
    try rfl

theorem safe (rest : Algebra Word) (wide : Bool) (rows lanes : Nat) (s : State Word)
    (b : RegionName → Nat) (shape : rows ≤ 3)
    (input : 107712 ≤ b "candidate_vto_copy_3") (output : rows ≤ b "candidate_vlinalg_vector_norm") :
    Safety.traceSafeList (model rest) b (code wide rows lanes).surfaceBody s := by
  cases wide <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      model, ReductionModel.model, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | intro lane
      have row := i.isLt
      exact Nat.lt_of_lt_of_le (by omega) input

theorem frame (rest : Algebra Word) (wide : Bool) (rows lanes : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ "candidate_vlinalg_vector_norm" ∨ rows ≤ i) :
    (execute rest wide rows lanes s).val.mem r i = s.mem r i := by
  cases wide <;> simp only [execute] <;>
    exact DenseRoundtrip.dense_frame rows "candidate_vlinalg_vector_norm" _ _ r i outside

private theorem stored_zero_norm (rest : Algebra Word) (lanes : Nat) (square : Fin lanes → Word)
    (zeroSquares : ∀ j, square j = store16 zero16) :
    Cell.mk .bf16 ((model rest).cast none .real .bf16
      ((model rest).unary none .sqrt ((model rest).cast none .bf16 .real
        (ReductionModel.ordered (Graph.model (scalarModel rest)) none .bf16 lanes square)))) =
      Cell.mk .bf16 (store16 zero16) := by
  have widen : (model rest).cast none .bf16 .real (store16 zero16) = store32 zero32 := by
    change store32 (to32 zero16) = _
    rw [positive_zero_from_bf16]
  have narrow : (model rest).cast none .real .bf16 (store32 zero32) = store16 zero16 := by
    change store16 (to16 zero32) = _
    exact congrArg store16 (by decide +kernel)
  rw [ordered_bf16_zero rest none lanes square zeroSquares, widen, sqrt_zero, narrow]

private theorem square_candidate_cell (rest : Algebra Word) (s : State Word) (offset : Nat)
    (input : s.mem "candidate_vto_copy_3" offset = Cell.mk .bf16 (store16 candidateMomentum)) :
    let value := (s.mem "candidate_vto_copy_3" offset).read .bf16
    (model rest).binary none .bf16 .mul value value = store16 zero16 := by
  simp only [input, Cell.read_same]
  change store16 (FP.mul .ieeeValue candidateMomentum candidateMomentum) = _
  exact congrArg store16 norm_words.2.1

theorem words (rest : Algebra Word) (wide : Bool) (rows lanes : Nat) (s : State Word)
    (shape : rows ≤ 3)
    (input : ∀ j < 107712, s.mem "candidate_vto_copy_3" j = Cell.mk .bf16 (store16 candidateMomentum)) :
    ∀ i < rows, (execute rest wide rows lanes s).val.mem "candidate_vlinalg_vector_norm" i =
      Cell.mk .bf16 (store16 zero16) := by
  cases wide <;> intro i inside <;> simp only [execute] <;>
    rw [PointwiseScratch.dense_at rows "candidate_vlinalg_vector_norm" _ _ i inside]
  all_goals
    refine stored_zero_norm rest lanes _ ?_
    intro lane
    refine square_candidate_cell rest s _ (input _ ?_)
    omega

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateNorm
