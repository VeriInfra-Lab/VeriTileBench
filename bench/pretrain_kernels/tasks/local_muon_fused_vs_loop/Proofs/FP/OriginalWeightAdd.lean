import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalFirstMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalWeightAdd

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph
open VeriTile.Triton.FP.PermutePair (Word store16)

noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000

def code (stem : String) (input direction output : RegionName) (rows offset : Nat) (wide first : Bool) :
    ComputeKernel :=
  match wide, first with
  | Bool.false, Bool.true => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"]
    (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(input) + ((((p_z / $(136)) % $(264)) * $(136)) + (p_z % $(136))), dtype=tl.bfloat16) + (tl.load($(direction) + (((p_z % $(136)) * $(264)) + ((p_z / $(136)) % $(264))), dtype=tl.bfloat16) * -0.03249615361854385))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | Bool.false, Bool.false => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"]
    (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(input) + ((((p_z / $(136)) % $(264)) * $(136)) + (p_z % $(136)) + $(offset)), dtype=tl.bfloat16) + (tl.load($(direction) + (((p_z % $(136)) * $(264)) + ((p_z / $(136)) % $(264))), dtype=tl.bfloat16) * -0.03249615361854385))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | Bool.true, Bool.true => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"]
    (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(input) + ((((p_z / $(264)) % $(136)) * $(264)) + (p_z % $(264))), dtype=tl.bfloat16) + (tl.load($(direction) + ((((p_z / $(264)) % $(136)) * $(264)) + (p_z % $(264))), dtype=tl.bfloat16) * -0.03249615361854385))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | Bool.true, Bool.false => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"]
    (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(input) + ((((p_z / $(264)) % $(136)) * $(264)) + (p_z % $(264)) + $(offset)), dtype=tl.bfloat16) + (tl.load($(direction) + ((((p_z / $(264)) % $(136)) * $(264)) + (p_z % $(264))), dtype=tl.bfloat16) * -0.03249615361854385))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })

structure Stage where
  position : Nat
  group : Nat
  input : RegionName
  direction : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨23,0,"vselect_scatter_1","vaddmm_9","vadd"⟩,
  ⟨48,1,"vselect_scatter_4","vaddmm_19","vadd_1"⟩,
  ⟨73,2,"vselect_scatter_7","vaddmm_29","vadd_2"⟩]

def stageCode (stage : Stage) (wide : Bool) : ComputeKernel :=
  code ("r" ++ toString stage.position) stage.input stage.direction stage.output 35904
    (35904*stage.group) wide (decide (stage.group = 0))

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i] Bool.false).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[stages[i].position]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i] Bool.true).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].position]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

def execute (rest : Algebra Word) (stem : String) (input direction output : RegionName)
    (rows offset : Nat) (wide first : Bool) (s : State Word) :
    {t : State Word // run (model rest) (code stem input direction output rows offset wide first).surfaceBody s = some t} := by
  cases wide <;> cases first
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (stem : String) (input direction output : RegionName)
    (rows offset : Nat) (wide first : Bool) (offsetFit : offset ≤ 71808) (s : State Word)
    (b : RegionName → Nat) (inputFit : 107712 ≤ b input) (directionFit : 35904 ≤ b direction)
    (outputFit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (code stem input direction output rows offset wide first).surfaceBody s := by
  cases wide <;> cases first <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le outputFit
    | exact Nat.lt_of_lt_of_le (by omega) inputFit
    | exact Nat.lt_of_lt_of_le (by omega) directionFit

theorem frame (rest : Algebra Word) (stem : String) (input direction output : RegionName)
    (rows offset : Nat) (wide first : Bool) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ rows ≤ i) :
    (execute rest stem input direction output rows offset wide first s).val.mem r i = s.mem r i := by
  cases wide <;> cases first <;> exact DenseRoundtrip.dense_frame rows output _ _ r i outside

theorem words (rest : Algebra Word) (stem : String) (input direction output : RegionName)
    (rows offset : Nat) (wide first : Bool) (offsetFit : offset ≤ 71808) (s : State Word)
    (inputWords : ∀ i < 107712, s.mem input i = Cell.mk .bf16 (store16 zero16))
    (directionWords : ∀ i < 35904, s.mem direction i = Cell.mk .bf16 (store16 zero16))
    : ∀ i < rows, (execute rest stem input direction output rows offset wide first s).val.mem output i = Cell.mk .bf16 (store16 zero16) := by
  intro i inside
  cases wide <;> cases first <;> simp only [execute]
  all_goals
    rw [PointwiseScratch.dense_at rows output _ _ i inside]
    try simp only [numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex,integralMod,
      integralFloorDiv,ofFloat,toFloat,Fin.val_mk]
    rw [inputWords _ (by omega)]
    rw [directionWords _ (by omega)]
    simp only [Cell.read_same]
    norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
      (show FloatDType.real ≠ .bf16 from by decide)]
    exact congrArg store16 (show FP.add .ieeeValue zero16
      (FP.mul .ieeeValue zero16 (to16 updateScale)) = zero16 from by decide +kernel)

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalWeightAdd
