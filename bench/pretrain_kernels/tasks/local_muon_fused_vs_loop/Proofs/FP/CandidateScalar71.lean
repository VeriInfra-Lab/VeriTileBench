import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar71

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows cols : Nat) : ComputeKernel :=
  let candidate_vbaddbmm_4_ptr : RegionName := "candidate_vbaddbmm_4"
  let candidate_vto_copy_7_ptr : RegionName := "candidate_vto_copy_7"
  if cols = 136 then triton {
    r71_z = tl.arange($(rows))
    r71_value = tl.load($(candidate_vbaddbmm_4_ptr) + ((((r71_z / $(35904)) % $(3)) * $(35904)) + ((r71_z % $(cols)) * $(35904/cols)) + ((r71_z / $(cols)) % $(264))), dtype=tl.bfloat16)
    r71_value = r71_value.to(tl.float32)
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(candidate_vto_copy_7_ptr) + r71_z, r71_value)
  } else triton {
    r71_z = tl.arange($(rows))
    r71_value = tl.load($(candidate_vbaddbmm_4_ptr) + ((((r71_z / $(35904)) % $(3)) * $(35904)) + (((r71_z / $(cols)) % $(35904/cols)) * $(cols)) + (r71_z % $(cols))), dtype=tl.bfloat16)
    r71_value = r71_value.to(tl.float32)
    r71_value = tl.broadcast_to(r71_value, [$(rows)])
    tl.store($(candidate_vto_copy_7_ptr) + r71_z, r71_value)
  }

theorem narrow_source : (code 107712 136).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[71]! := rfl

theorem wide_source : (code 107712 264).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[71]! := rfl

def execute (rest : Algebra Word) (rows cols : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows cols).surfaceBody s = some t} := by
  by_cases h : cols = 136
  all_goals
    refine ⟨?_,?_⟩
    swap
    simp [code, h, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
      State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
    try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (b : RegionName → Nat)
    (read0 : 107712 ≤ b "candidate_vbaddbmm_4")
    (out : rows ≤ b "candidate_vto_copy_7") :
    Safety.traceSafeList (model rest) b (code rows cols).surfaceBody s := by
  rcases layout with rfl | rfl <;>
    simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    try intro j
    try have indexBound := j.isLt
    first
    | exact j.isLt.trans_le out
    | exact Nat.lt_of_lt_of_le (by omega) read0

theorem frame (rest : Algebra Word) (rows cols : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vto_copy_7" ∨ rows ≤ i) :
    (execute rest rows cols s).val.mem r i = s.mem r i := by
  by_cases h : cols = 136 <;> simp only [execute,h,dif_pos,dif_neg] <;>
    exact DenseRoundtrip.dense_frame rows "candidate_vto_copy_7" _ _ r i outside

theorem words (rest : Algebra Word) (rows : Nat) (cols : Nat) (layout : cols = 136 ∨ cols = 264)
    (s : State Word) (x0 : Word)
    (source0 : ∀ i < 107712, s.mem "candidate_vbaddbmm_4" i = Cell.mk .bf16 x0)
    : ∀ i < rows, (execute rest rows cols s).val.mem "candidate_vto_copy_7" i =
      Cell.mk .real (store32 (to32 x0.bf)) := by
  intro i inside
  rcases layout with rfl | rfl <;>
    simp only [execute, dif_pos, dite_false, show 264 ≠ 136 from by decide] <;>
    rw [PointwiseScratch.dense_at rows "candidate_vto_copy_7" _ _ i inside]
  all_goals try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk]
  all_goals rw [source0 _ (by omega)]
  all_goals try simp only [Cell.read_same]
  all_goals
    first
    | rfl
    | norm_num [model, ReductionModel.model, Graph.model, Graph.scalar, scalarModel, sourceLiteral,
        (show FloatDType.real ≠ .bf16 from by decide),
        (show FloatDType.fp32 ≠ .bf16 from by decide)] <;> rfl

#axiomsClean narrow_source
#axiomsClean wide_source
#axiomsClean safe
#axiomsClean frame
#axiomsClean words

end
end VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar71
