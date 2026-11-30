import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalFirstMomentum
import bench.pretrain_kernels.tasks.local_muon_bmm_vs_loop.Proofs.FP.RegisterTemplate

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalScatter

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph
open VeriTile.Triton.FP.PermutePair (Word store16 store32)

noncomputable section
set_option maxHeartbeats 11500000
set_option maxRecDepth 18000

def first (localInput output : RegionName) (rows cols : Nat) : ComputeKernel := triton {
  r1_z = tl.arange($(rows))
  r1_value = tl.where((((r1_z / $(35904)) % $(3)) == $(0)), tl.load($(localInput) + ((((r1_z / $(cols)) % $(35904/cols)) * $(cols)) + (r1_z % $(cols))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
  r1_value = r1_value.to(tl.bfloat16)
  r1_value = tl.broadcast_to(r1_value, [$(rows)])
  tl.store($(output) + r1_z, r1_value)
}

def code (stem : String) (localInput retained output : RegionName) (group rows cols : Nat) : ComputeKernel :=
  muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.where((((z / $(35904)) % $(3)) == $(group)), tl.load($(localInput) + ((((z / $(cols)) % $(35904/cols)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16), tl.load($(retained) + ((((z / $(35904)) % $(3)) * $(35904)) + (((z / $(cols)) % $(35904/cols)) * $(cols)) + (z % $(cols))), dtype=tl.bfloat16))
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })

structure Stage where
  number : Nat
  group : Nat
  localInput : RegionName
  retained : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨22,0,"vmul","parameter0","vselect_scatter_1"⟩,
  ⟨24,0,"vadd","vselect_scatter_1","vselect_scatter_2"⟩,
  ⟨26,1,"vlerp_2","vselect_scatter","vselect_scatter_3"⟩,
  ⟨47,1,"vmul_1","vselect_scatter_2","vselect_scatter_4"⟩,
  ⟨49,1,"vadd_1","vselect_scatter_4","vselect_scatter_5"⟩,
  ⟨51,2,"vlerp_4","vselect_scatter_3","vselect_scatter_6"⟩,
  ⟨72,2,"vmul_2","vselect_scatter_5","vselect_scatter_7"⟩,
  ⟨74,2,"vadd_2","vselect_scatter_7","vselect_scatter_8"⟩]

def stageCode (stage : Stage) (cols : Nat) : ComputeKernel :=
  code ("r" ++ toString stage.number) stage.localInput stage.retained stage.output stage.group 107712 cols

theorem first_narrow :
    (first "vlerp" "vselect_scatter" 107712 136).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[1]! := rfl

theorem first_wide :
    (first "vlerp" "vselect_scatter" 107712 264).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[1]! := rfl

theorem narrow_source (i : Fin stages.length) :
    (stageCode stages[i] 136).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode stages[i] 264).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

def program (initial : Bool) (stem : String) (localInput retained output : RegionName)
    (group rows cols : Nat) : ComputeKernel :=
  if initial then first localInput output rows cols else code stem localInput retained output group rows cols

def execute (rest : Algebra Word) (initial : Bool) (stem : String)
    (localInput retained output : RegionName) (group rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (program initial stem localInput retained output group rows cols).surfaceBody s =
      some t} := by
  cases initial
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [program, first, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (initial : Bool) (stem : String)
    (localInput retained output : RegionName) (group rows cols : Nat)
    (layout : cols = 136 ∨ cols = 264) (s : State Word) (b : RegionName → Nat)
    (localFit : 35904 ≤ b localInput) (retainedFit : initial = Bool.false → 107712 ≤ b retained)
    (outputFit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (program initial stem localInput retained output group rows cols).surfaceBody s := by
  cases initial <;> rcases layout with rfl | rfl <;>
    simp [program, first, code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le outputFit
    | exact Nat.lt_of_lt_of_le (by omega) localFit
    | exact Nat.lt_of_lt_of_le (by omega) (retainedFit rfl)

theorem frame (rest : Algebra Word) (initial : Bool) (stem : String)
    (localInput retained output : RegionName) (group rows cols : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ output ∨ rows ≤ i) :
    (execute rest initial stem localInput retained output group rows cols s).val.mem r i = s.mem r i := by
  cases initial <;> exact DenseRoundtrip.dense_frame rows output _ _ r i outside

private theorem localAddress (i cols : Nat) (layout : cols = 136 ∨ cols = 264) :
    i / cols % (35904 / cols) * cols + i % cols < 35904 := by
  rcases layout with rfl | rfl <;> omega

private theorem retainedAddress (i cols : Nat) (layout : cols = 136 ∨ cols = 264) :
    i / 35904 % 3 * 35904 + i / cols % (35904 / cols) * cols + i % cols < 107712 := by
  rcases layout with rfl | rfl <;> omega

theorem words (rest : Algebra Word) (initial : Bool) (stem : String)
    (localInput retained output : RegionName) (group rows cols : Nat)
    (layout : cols = 136 ∨ cols = 264) (s : State Word)
    (localWords : ∀ i < 35904, s.mem localInput i = Cell.mk .bf16 (store16 zero16))
    (retainedWords : initial = Bool.false → ∀ i < 107712, s.mem retained i = Cell.mk .bf16 (store16 zero16)) :
    ∀ i < rows, (execute rest initial stem localInput retained output group rows cols s).val.mem output i =
      Cell.mk .bf16 (store16 zero16) := by
  intro i inside
  cases initial <;> simp only [execute]
  all_goals
    rw [PointwiseScratch.dense_at rows output _ _ i inside]
    try simp only [numeric,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,
      integralMod,integralFloorDiv,ofFloat,toFloat,Fin.val_mk]
    rw [localWords _ (localAddress i cols layout)]
  · rw [retainedWords rfl _ (retainedAddress i cols layout)]
    simp only [Cell.read_same, Bool.cond_eq_if, ite_self]
    exact congrArg (Cell.mk .bf16) (Graph.cast_same (scalarModel rest) none .bf16 (store16 zero16))
  · have literal (p : Option ComputeDType) :
        (model rest).cast p .real .bf16 ((model rest).literal p .real 0.0) = store16 zero16 := by
      simp only [show (0.0 : ℝ) = 0 from by norm_num]
      have z : to16 zero32 = zero16 := by decide +kernel
      have f32 : (store32 zero32).f32 = zero32 := rfl
      simp [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral, f32, z]
    simp only [literal, Cell.read_same, Bool.cond_eq_if, ite_self]
    exact congrArg (Cell.mk .bf16) (Graph.cast_same (scalarModel rest) none .bf16 (store16 zero16))

#axiomsClean first_narrow
#axiomsClean first_wide
#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalScatter
