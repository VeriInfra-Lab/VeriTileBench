import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateGramScale

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateGramSelect

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Triton.FP.PermutePair (Word store16)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

def maskCode (stem : String) (output : RegionName) (rows : Nat) : ComputeKernel :=
  muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = (tl.cast(((z / $(136)) % $(136)), tl.int64) <= tl.cast((z % $(136)), tl.int64))
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })

def selectCode (stem : String) (mask input output : RegionName) (rows : Nat) : ComputeKernel :=
  muon_register_template ["z" => stem ++ "_z", "v" => stem ++ "_value"] (triton {
    z = tl.arange($(rows))
    v = tl.where(tl.load($(mask) + ((((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.int1), tl.load($(input) + ((((z / $(18496)) % $(3)) * $(18496)) + (((z / $(136)) % $(136)) * $(136)) + (z % $(136))), dtype=tl.bfloat16), tl.load($(input) + ((((z / $(18496)) % $(3)) * $(18496)) + ((z % $(136)) * $(136)) + ((z / $(136)) % $(136))), dtype=tl.bfloat16))
    v = v.to(tl.bfloat16)
    v = tl.broadcast_to(v, [$(rows)])
    tl.store($(output) + z, v)
  })

structure Stage where
  number : Nat
  mask : RegionName
  input : RegionName
  output : RegionName

def stages : List Stage := [
  ⟨14,"candidate_vle","candidate_vmul","candidate_vwhere"⟩,
  ⟨20,"candidate_vle_1","candidate_vadd","candidate_vwhere_1"⟩,
  ⟨25,"candidate_vle_2","candidate_vmul_3","candidate_vwhere_2"⟩,
  ⟨31,"candidate_vle_3","candidate_vadd_1","candidate_vwhere_3"⟩,
  ⟨36,"candidate_vle_4","candidate_vmul_6","candidate_vwhere_4"⟩,
  ⟨42,"candidate_vle_5","candidate_vadd_2","candidate_vwhere_5"⟩,
  ⟨47,"candidate_vle_6","candidate_vmul_9","candidate_vwhere_6"⟩,
  ⟨53,"candidate_vle_7","candidate_vadd_3","candidate_vwhere_7"⟩,
  ⟨58,"candidate_vle_8","candidate_vmul_12","candidate_vwhere_8"⟩,
  ⟨64,"candidate_vle_9","candidate_vadd_4","candidate_vwhere_9"⟩]

def maskStage (stage : Stage) : ComputeKernel :=
  maskCode ("r" ++ toString stage.number) stage.mask 18496

def selectStage (stage : Stage) : ComputeKernel :=
  selectCode ("r" ++ toString (stage.number+1)) stage.mask stage.input stage.output 55488

theorem narrow_source (i : Fin stages.length) :
    let stage := stages[i]
    (maskStage stage).surfaceBody = local_muon_fused_vs_loop.StageSources.candidateStages[stage.number]! ∧
      (selectStage stage).surfaceBody =
        local_muon_fused_vs_loop.StageSources.candidateStages[stage.number+1]! := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem wide_source (i : Fin stages.length) :
    let stage := stages[i]
    (maskStage stage).surfaceBody = local_muon_fused_vs_loop_wide.StageSources.candidateStages[stage.number]! ∧
      (selectStage stage).surfaceBody =
        local_muon_fused_vs_loop_wide.StageSources.candidateStages[stage.number+1]! := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

attribute [local irreducible] List.finRange TileShape.allIndices
set_option linter.unusedSimpArgs false

def executeMask (rest : Algebra Word) (stem : String) (output : RegionName)
    (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (maskCode stem output rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [maskCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLe, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safeMask (rest : Algebra Word) (stem : String) (output : RegionName)
    (rows : Nat) (s : State Word) (b : RegionName → Nat) (fit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (maskCode stem output rows).surfaceBody s := by
  simp [maskCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, numericLe, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  intro i
  exact i.isLt.trans_le fit

theorem frameMask (rest : Algebra Word) (stem : String) (output : RegionName)
    (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ rows ≤ i) :
    (executeMask rest stem output rows s).val.mem r i = s.mem r i :=
  DenseRoundtrip.dense_frame rows output _ _ r i outside

def executeSelect (rest : Algebra Word) (stem : String) (mask input output : RegionName)
    (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (selectCode stem mask input output rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [selectCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safeSelect (rest : Algebra Word) (stem : String) (mask input output : RegionName)
    (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (maskFit : 18496 ≤ b mask) (inputFit : 55488 ≤ b input) (outputFit : rows ≤ b output) :
    Safety.traceSafeList (model rest) b (selectCode stem mask input output rows).surfaceBody s := by
  simp [selectCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le outputFit
    | exact Nat.lt_of_lt_of_le (by omega) maskFit
    | exact Nat.lt_of_lt_of_le (by omega) inputFit

theorem frameSelect (rest : Algebra Word) (stem : String) (mask input output : RegionName)
    (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ output ∨ rows ≤ i) :
    (executeSelect rest stem mask input output rows s).val.mem r i = s.mem r i :=
  DenseRoundtrip.dense_frame rows output _ _ r i outside

theorem select_words (rest : Algebra Word) (stem : String) (mask input output : RegionName)
    (rows : Nat) (s : State Word) (word : FP.Value .bf16)
    (cells : ∀ i < 55488, s.mem input i = Cell.mk .bf16 (store16 word)) :
    ∀ i < rows, (executeSelect rest stem mask input output rows s).val.mem output i =
      Cell.mk .bf16 (store16 word) := by
  intro i inside
  simp only [executeSelect]
  rw [PointwiseScratch.dense_at rows output _ _ i inside]
  try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, integralMod,
    integralFloorDiv, ofFloat, toFloat, Fin.val_mk]
  rw [cells _ (CandidateGramScale.load_address i), cells _ (by omega)]
  simp only [Cell.read_same, ite_self, Bool.cond_eq_if]
  exact congrArg (Cell.mk .bf16)
    (VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph.Graph.cast_same
      (scalarModel rest) none .bf16 (store16 word))

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safeMask
#axiomsClean frameMask
#axiomsClean safeSelect
#axiomsClean frameSelect
#axiomsClean select_words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateGramSelect
