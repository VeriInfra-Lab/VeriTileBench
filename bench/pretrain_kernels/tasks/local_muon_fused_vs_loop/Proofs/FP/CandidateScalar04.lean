import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateInputCopy

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar04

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

def code (rows : Nat) : ComputeKernel :=
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r4_z = tl.arange($(rows))
    r4_value = (1.0 - 0.95)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(rows)])
    tl.store($(candidate_vsub_1_ptr) + r4_z, r4_value)
  }

theorem narrow_source : (code 107712).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[4]! := rfl

theorem wide_source : (code 107712).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[4]! := rfl

def execute (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat)
    (s : State Word) (b : RegionName → Nat)

    (out : rows ≤ b "candidate_vsub_1") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
      Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro j
    exact j.isLt.trans_le out

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vsub_1" ∨ rows ≤ i) :
    (execute rest rows s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "candidate_vsub_1" _ _ r i outside

theorem words (rest : Algebra Word) (rows : Nat)
    (s : State Word)

    : ∀ i < rows, (execute rest rows s).val.mem "candidate_vsub_1" i =
      Cell.mk .real (store32 (FP.sub .ieeeValue (FP.Value.ofBits .fp32 0x3f800000) momentum)) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows "candidate_vsub_1" _ _ i inside]
  try simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, ofFloat, toFloat, Fin.val_mk]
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
end VeriTile.Triton.FP.MuonFusedUniform.CandidateScalar04
