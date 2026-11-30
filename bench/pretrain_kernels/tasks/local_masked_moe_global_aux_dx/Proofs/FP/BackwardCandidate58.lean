import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Backward.Candidate58

open VeriTile Triton FP.Structural FP.DenseRoundtrip FP.PointwiseScratch
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (load_fp32 cast_real_identity)
open VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph (singleton_scatter_zero)
open CounterexampleInputs (bounds model)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

def source (rows : Nat) : ComputeKernel :=
  let candidate_vmul_17_ptr : RegionName := "candidate_vmul_17"
  let candidate_vsum_13_ptr : RegionName := "candidate_vsum_13"
  triton {
    r58_z = tl.arange($(rows))
    r58_lane = tl.arange($(16))
    r58_value = tl.sum(tl.load($(candidate_vmul_17_ptr) + ((r58_z[:, None] * $(16)) + r58_lane[None, :]), dtype=tl.float32), axis=1)
    r58_value = r58_value.to(tl.float32)
    r58_value = tl.broadcast_to(r58_value, [$(rows)])
    tl.store($(candidate_vsum_13_ptr) + r58_z, r58_value)
  }

theorem source_exact : StageSources.candidateStages[58]! = (source 32).surfaceBody := rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (source rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (readFit0 : 512 ≤ b "candidate_vmul_17")
    (fit : rows ≤ 32) (out : rows ≤ b "candidate_vsum_13") :
    Safety.traceSafeList (model rest) b (source rows).surfaceBody s := by
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | exact readFit0
    | apply Nat.lt_of_lt_of_le _ readFit0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | exact out
    | omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (q : RegionName) (off : Nat) (outside : q ≠ "candidate_vsum_13" ∨ rows ≤ off) :
    (evaluate rest rows s).val.mem q off = s.mem q off := by
  simp only [evaluate]
  try rw [singleton_scatter_zero]
  exact dense_frame rows "candidate_vsum_13" _ _ q off outside

#axiomsClean source_exact
#axiomsClean safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Backward.Candidate58
