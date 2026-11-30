import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.OriginalClamp

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalDivide

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Bench.PretrainKernels

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

def code (wide : Bool) (stem : String) (values floor output : RegionName) (rows : Nat) : ComputeKernel :=
  match wide with
  | Bool.false => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(values) + (((p_z % $(264)) * $(136)) + ((p_z / $(264)) % $(136))), dtype=tl.bfloat16) / tl.load($(floor) + $(0), dtype=tl.bfloat16))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })
  | Bool.true => muon_register_template ["p_z" => stem ++ "_z", "p_value" => stem ++ "_value"] (triton {
    p_z = tl.arange($(rows))
    p_value = (tl.load($(values) + ((((p_z / $(264)) % $(136)) * $(264)) + (p_z % $(264))), dtype=tl.bfloat16) / tl.load($(floor) + $(0), dtype=tl.bfloat16))
    p_value = p_value.to(tl.bfloat16)
    p_value = tl.broadcast_to(p_value, [$(rows)])
    tl.store($(output) + p_z, p_value)
  })

structure Stage where
  number : Nat
  values : RegionName
  floor : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨5,"vlerp_1","vclamp","vdiv"⟩,
  ⟨30,"vlerp_3","vclamp_1","vdiv_1"⟩,
  ⟨55,"vlerp_5","vclamp_2","vdiv_2"⟩]

def stageCode (wide : Bool) (entry : Stage) : ComputeKernel :=
  code wide ("r" ++ toString entry.number) entry.values entry.floor entry.output 35904

theorem narrow_source (i : Fin stages.length) :
    (stageCode Bool.false stages[i]).surfaceBody =
      local_muon_fused_vs_loop.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

theorem wide_source (i : Fin stages.length) :
    (stageCode Bool.true stages[i]).surfaceBody =
      local_muon_fused_vs_loop_wide.StageSources.originalStages[stages[i].number]! := by
  fin_cases i <;> rfl

attribute [local irreducible] List.finRange TileShape.allIndices

def execute (rest : Algebra Word) (wide : Bool) (stem : String) (valuesRegion floorRegion outputRegion : RegionName) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code wide stem valuesRegion floorRegion outputRegion rows).surfaceBody s = some t} := by
  cases wide
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (wide : Bool) (stem : String) (valuesRegion floorRegion outputRegion : RegionName) (rows : Nat) (s : State Word)
    (b : RegionName → Nat) (values : 35904 ≤ b valuesRegion)
    (norms : 1 ≤ b floorRegion) (output : rows ≤ b outputRegion) :
    Safety.traceSafeList (model rest) b (code wide stem valuesRegion floorRegion outputRegion rows).surfaceBody s := by
  cases wide <;>
    simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
      Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) values
    | exact Nat.lt_of_lt_of_le (by omega) norms

theorem frame (rest : Algebra Word) (wide : Bool) (stem : String) (valuesRegion floorRegion outputRegion : RegionName) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r ≠ outputRegion ∨ rows ≤ i) :
    (execute rest wide stem valuesRegion floorRegion outputRegion rows s).val.mem r i = s.mem r i := by
  cases wide <;> simp only [execute] <;>
    exact DenseRoundtrip.dense_frame rows outputRegion _ _ r i outside

private theorem divide_word (rest : Algebra Word) (p q : Option ComputeDType)
    (numerator denominator : FP.Value .bf16) :
    (model rest).cast q .real .bf16
      ((model rest).binary p .real .div
        ((model rest).cast p .bf16 .real (store16 numerator))
        ((model rest).cast p .bf16 .real (store16 denominator))) =
    store16 (to16 (FP.div .ieeeValue (to32 numerator) (to32 denominator))) := rfl

private theorem divided_cell (rest : Algebra Word) (p q : Option ComputeDType) (valuesRegion floorRegion : RegionName) (s : State Word)
    (i j : Nat)
    (value : s.mem valuesRegion i = Cell.mk .bf16 (store16 zero16))
    (floor : s.mem floorRegion j = Cell.mk .bf16 (store16 epsilon)) :
    Cell.mk .bf16 ((model rest).cast q .real .bf16
      ((model rest).binary p .real .div
        ((model rest).cast p .bf16 .real ((s.mem valuesRegion i).read .bf16))
        ((model rest).cast p .bf16 .real ((s.mem floorRegion j).read .bf16)))) =
      Cell.mk .bf16 (store16 zero16) := by
  simp only [value, floor, Cell.read_same]
  have quotient : to16 (FP.div .ieeeValue (to32 zero16) (to32 epsilon)) = zero16 := by
    simpa only [referenceStart, momentum_words.1] using divided_words.1
  rw [divide_word, quotient]

theorem words (rest : Algebra Word) (wide : Bool) (stem : String) (valuesRegion floorRegion outputRegion : RegionName) (rows : Nat) (s : State Word)
    (values : ∀ i < 35904, s.mem valuesRegion i = Cell.mk .bf16 (store16 zero16))
    (norms : s.mem floorRegion 0 = Cell.mk .bf16 (store16 epsilon)) :
    ∀ i < rows, (execute rest wide stem valuesRegion floorRegion outputRegion rows s).val.mem outputRegion i =
      Cell.mk .bf16 (store16 zero16) := by
  cases wide <;> intro i inside <;> simp only [execute] <;>
    rw [PointwiseScratch.dense_at rows outputRegion _ _ i inside]
  all_goals
    refine divided_cell rest _ _ valuesRegion floorRegion s _ 0 (values _ ?_) norms <;> omega

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalDivide
