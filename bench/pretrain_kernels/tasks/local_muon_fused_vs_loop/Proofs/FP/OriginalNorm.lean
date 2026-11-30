import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalNorm

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 19000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def code (wide : Bool) (stem : String) (input output : RegionName) (lanes : Nat) : ComputeKernel :=
  match wide with
  | Bool.false => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value", "p_lane" => stem ++ "_lane"] (triton {
    p_z = tl.arange($(1))
    p_lane = tl.arange($(lanes))
    p_value = tl.sqrt(tl.sum(tl.load($(input) + (((p_lane[None, :] % $(264)) * $(136)) + ((p_lane[None, :] / $(264)) % $(136))), dtype=tl.bfloat16) * tl.load($(input) + (((p_lane[None, :] % $(264)) * $(136)) + ((p_lane[None, :] / $(264)) % $(136))), dtype=tl.bfloat16), axis=1))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(1)])
    tl.store($(output) + p_z, p_value)
  })
  | Bool.true => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value", "p_lane" => stem ++ "_lane"] (triton {
    p_z = tl.arange($(1))
    p_lane = tl.arange($(lanes))
    p_value = tl.sqrt(tl.sum(tl.load($(input) + ((((p_lane[None, :] / $(264)) % $(136)) * $(264)) + (p_lane[None, :] % $(264))), dtype=tl.bfloat16) * tl.load($(input) + ((((p_lane[None, :] / $(264)) % $(136)) * $(264)) + (p_lane[None, :] % $(264))), dtype=tl.bfloat16), axis=1))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(1)])
    tl.store($(output) + p_z, p_value)
  })

def indices : List (Nat × RegionName × RegionName) := [(3,"vlerp_1","vlinalg_vector_norm"),
  (28,"vlerp_3","vlinalg_vector_norm_1"),
  (53,"vlerp_5","vlinalg_vector_norm_2")]

def stageCode (wide : Bool) (entry : Nat × RegionName × RegionName) : ComputeKernel :=
  code wide ("r" ++ toString entry.1) entry.2.1 entry.2.2 35904

theorem narrow_source (i : Fin indices.length) :
    (stageCode Bool.false indices[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[indices[i].1]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin indices.length) :
    (stageCode Bool.true indices[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[indices[i].1]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices

def execute (rest : Algebra Word) (wide : Bool) (stem : String) (inputRegion outputRegion : RegionName) (lanes : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code wide stem inputRegion outputRegion lanes).surfaceBody s = some t} := by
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

theorem safe (rest : Algebra Word) (wide : Bool) (stem : String) (inputRegion outputRegion : RegionName) (lanes : Nat) (s : State Word)
    (b : RegionName → Nat)
    (input : 35904 ≤ b inputRegion) (output : 1 ≤ b outputRegion) :
    Safety.traceSafeList (model rest) b (code wide stem inputRegion outputRegion lanes).surfaceBody s := by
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
    try intro i
    first
    | exact Nat.lt_of_lt_of_le (by decide) output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frame (rest : Algebra Word) (wide : Bool) (stem : String) (inputRegion outputRegion : RegionName) (lanes : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ outputRegion ∨ 1 ≤ i) :
    (execute rest wide stem inputRegion outputRegion lanes s).val.mem r i = s.mem r i := by
  cases wide <;> simp only [execute] <;>
    exact State.scatter_frame outputRegion (fun _ : TileIndex [1] => 0) _ _ r i
      (outside.imp_right fun h _ _ => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) h)) _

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

private theorem square_zero_cell (rest : Algebra Word) (inputRegion : RegionName) (s : State Word) (offset : Nat)
    (input : s.mem inputRegion offset = Cell.mk .bf16 (store16 zero16)) :
    let value := (s.mem inputRegion offset).read .bf16
    (model rest).binary none .bf16 .mul value value = store16 zero16 := by
  simp only [input, Cell.read_same]
  change store16 (FP.mul .ieeeValue zero16 zero16) = _
  exact congrArg store16 (by decide +kernel)

theorem words (rest : Algebra Word) (wide : Bool) (stem : String) (inputRegion outputRegion : RegionName) (lanes : Nat) (s : State Word)

    (input : ∀ j < 35904, s.mem inputRegion j = Cell.mk .bf16 (store16 zero16)) :
    ∀ i < 1, (execute rest wide stem inputRegion outputRegion lanes s).val.mem outputRegion i =
      Cell.mk .bf16 (store16 zero16) := by
  have unique : Function.Injective (fun _ : TileIndex [1] => (0 : Nat)) := by
    intro a b _
    have ha := a.1.isLt
    have hb := b.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (Subsingleton.elim _ _)
  intro i inside
  have index : i = 0 := by omega
  subst i
  let j : TileIndex [1] := (0,PUnit.unit)
  cases wide <;> simp only [execute] <;>
    erw [State.scatter_readback outputRegion (fun _ : TileIndex [1] => 0) _ _ j unique]
  all_goals
    refine stored_zero_norm rest lanes _ ?_
    intro lane
    refine square_zero_cell rest inputRegion s _ (input _ ?_)
    omega

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalNorm
