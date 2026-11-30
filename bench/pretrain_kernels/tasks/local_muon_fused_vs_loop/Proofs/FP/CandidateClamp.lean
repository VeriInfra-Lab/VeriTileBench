import bench.pretrain_kernels.tasks.local_muon_fused_vs_loop.Proofs.FP.CandidateNorm

namespace VeriTile.Triton.FP.MuonFusedUniform.CandidateClamp

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store16 store32)
open VeriTile.Bench.PretrainKernels
open VeriTile.Bench.PretrainKernels.local_muon_bmm_vs_loop
open VeriTile.Bench.PretrainKernels.local_triton_router_cast.SourceGraph

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vlinalg_vector_norm_ptr : RegionName := "candidate_vlinalg_vector_norm"
  let candidate_vclamp_min_ptr : RegionName := "candidate_vclamp_min"
  triton {
    r10_z = tl.arange($(rows))
    r10_value = tl.maximum(tl.load($(candidate_vlinalg_vector_norm_ptr) + r10_z, dtype=tl.bfloat16), tl.cast(0.0000001, tl.bfloat16))
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(rows)])
    tl.store($(candidate_vclamp_min_ptr) + r10_z, r10_value)
  }

theorem narrow_source : (code 3).surfaceBody =
    local_muon_fused_vs_loop.StageSources.candidateStages[10]! := rfl

theorem wide_source : (code 3).surfaceBody =
    local_muon_fused_vs_loop_wide.StageSources.candidateStages[10]! := rfl

def execute (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (input : rows ≤ b "candidate_vlinalg_vector_norm") (output : rows ≤ b "candidate_vclamp_min") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  all_goals repeat' constructor
  all_goals
    intro i
    first | exact i.isLt.trans_le input | exact i.isLt.trans_le output

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word) (r : RegionName) (i : Nat)
    (outside : r ≠ "candidate_vclamp_min" ∨ rows ≤ i) :
    (execute rest rows s).val.mem r i = s.mem r i := by
  simp only [execute]
  exact DenseRoundtrip.dense_frame rows "candidate_vclamp_min" _ _ r i outside

theorem words (rest : Algebra Word) (rows : Nat) (s : State Word)
    (norms : ∀ i < rows, s.mem "candidate_vlinalg_vector_norm" i = Cell.mk .bf16 (store16 zero16)) :
    ∀ i < rows, (execute rest rows s).val.mem "candidate_vclamp_min" i =
      Cell.mk .bf16 (store16 epsilon) := by
  intro i inside
  simp only [execute]
  rw [PointwiseScratch.dense_at rows "candidate_vclamp_min" _ _ i inside]
  try simp only [numeric, bop, Broadcast.leftIndex, Broadcast.rightIndex, ofFloat, toFloat, Fin.val_mk]
  rw [norms i inside, Cell.read_same]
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
end VeriTile.Triton.FP.MuonFusedUniform.CandidateClamp
