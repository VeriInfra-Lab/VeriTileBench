import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.OriginalFirstMomentum

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows cols : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vlerp_ptr : RegionName := "vlerp"
  triton {
    r0_z = tl.arange($(rows))
    r0_value = (tl.cast(0.0, tl.bfloat16) + (tl.load($(input0_ptr) + ((((r0_z / $(cols)) % $(35904/cols)) * $(cols)) + (r0_z % $(cols))), dtype=tl.bfloat16) - tl.cast(0.0, tl.bfloat16)) * 0.050000000000000044)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(rows)])
    tl.store($(vlerp_ptr) + r0_z, r0_value)
  }

theorem narrow_source : (code 35904 136).surfaceBody =
    local_muon_fused_vs_loop.StageSources.originalStages[0]! := rfl

theorem wide_source : (code 35904 264).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.originalStages[0]! := rfl

def execute (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows cols).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (b : RegionName → Nat)
    (input : 35904 ≤ b "input0") (output : rows ≤ b "vlerp") :
    Safety.traceSafeList (model rest) b (code rows cols).surfaceBody s := by
  rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
      Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
      Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le output
    | exact Nat.lt_of_lt_of_le (by omega) input

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "vlerp" ∨ rows ≤ i) :
    (execute rest rows cols s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "vlerp" _ _ r i outside

theorem words (rest : Algebra Word) (rows cols : Nat)
    (s : State Word)
    (source : ∀ i, s.mem "input0" i = Cell.mk .bf16 (store16 gradient)) :
    ∀ i < rows, (execute rest rows cols s).val.mem "vlerp" i =
      Cell.mk .bf16 (store16 zero16) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows "vlerp" _ _ i inside]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk, source, Cell.read_same]
  have observed (p : Option ComputeDType) :
      (model rest).literal p .bf16 0.050000000000000044 = store16 (to16 smooth) := by
    norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral]
  have zeroWord (p : Option ComputeDType) : (model rest).literal p .real 0.0 = store32 zero32 := by
    rw [show (0.0 : ℝ) = 0 from by norm_num]
    simp [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral]
  have narrowZero (p : Option ComputeDType) :
      (model rest).cast p .real .bf16 (store32 zero32) = store16 zero16 := by
    change store16 (to16 zero32) = _
    exact congrArg store16 (by decide +kernel)
  simp only [observed, zeroWord, narrowZero]
  change Cell.mk .bf16 (store16 referenceFirst) = _
  rw [first_words.1]

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.OriginalFirstMomentum
