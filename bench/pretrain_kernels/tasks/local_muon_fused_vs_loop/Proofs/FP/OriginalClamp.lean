import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalNorm

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalClamp

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def code (stem : String) (input output : RegionName) (rows : Nat) : ComputeKernel :=
  muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = tl.maximum(tl.load($(input) + $(0), dtype=tl.bfloat16), tl.cast(0.0000001, tl.bfloat16))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })

def indices : List (Nat × RegionName × RegionName) := [(4,"vlinalg_vector_norm","vclamp"),
  (29,"vlinalg_vector_norm_1","vclamp_1"),
  (54,"vlinalg_vector_norm_2","vclamp_2")]

def stageCode (entry : Nat × RegionName × RegionName) : ComputeKernel :=
  code ("r" ++ toString entry.1) entry.2.1 entry.2.2 1

theorem narrow_source (i : Fin indices.length) :
    (stageCode indices[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[indices[i].1]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin indices.length) :
    (stageCode indices[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[indices[i].1]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices

def execute (rest : Algebra Word) (stem : String) (inputRegion outputRegion : RegionName) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code stem inputRegion outputRegion rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (stem : String) (inputRegion outputRegion : RegionName) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (input : 1 ≤ b inputRegion) (output : rows ≤ b outputRegion) :
    Safety.traceSafeList (model rest) b (code stem inputRegion outputRegion rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro i
    first | exact Nat.lt_of_lt_of_le (by decide) input | exact i.isLt.trans_le output

theorem frame (rest : Algebra Word) (stem : String) (inputRegion outputRegion : RegionName) (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ outputRegion ∨ rows ≤ i) :
    (execute rest stem inputRegion outputRegion rows s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows outputRegion _ _ r i outside

theorem words (rest : Algebra Word) (stem : String) (inputRegion outputRegion : RegionName) (rows : Nat) (s : State Word)
    (norms : s.mem inputRegion 0 = Cell.mk .bf16 (store16 zero16)) :
    ∀ i < rows, (execute rest stem inputRegion outputRegion rows s).val.mem outputRegion i =
      Cell.mk .bf16 (store16 epsilon) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows outputRegion _ _ i inside]
  try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, ofFloat, toFloat, Fin.val_mk]
  rw [norms, Cell.read_same]
  have eps (p : Option ComputeDType) :
      (model rest).cast p .real .bf16 ((model rest).literal p .real 0.0000001) = store16 epsilon := by
    norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
      (show FloatDType.real ≠ .bf16 from by decide), epsilon] <;> rfl
  rw [eps]
  have clamped : FP.MaximumExact.Generic.maximumValue zero16 epsilon = epsilon := by decide +kernel
  change Cell.mk .bf16 (store16 (FP.MaximumExact.Generic.maximumValue zero16 epsilon)) = _
  rw [clamped]

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalClamp
