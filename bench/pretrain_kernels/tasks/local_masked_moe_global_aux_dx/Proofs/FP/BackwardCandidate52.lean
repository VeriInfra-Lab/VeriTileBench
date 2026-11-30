import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Backward.Candidate52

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
  let candidate_vbitwise_not_1_ptr : RegionName := "candidate_vbitwise_not_1"
  let candidate_vmul_15_ptr : RegionName := "candidate_vmul_15"
  let candidate_vmul_16_ptr : RegionName := "candidate_vmul_16"
  triton {
    r52_z = tl.arange($(rows))
    r52_value = (tl.load($(candidate_vmul_15_ptr) + (r52_z % $(16)), dtype=tl.float32) * tl.where(tl.load($(candidate_vbitwise_not_1_ptr) + ((r52_z / $(16)) % $(32)), dtype=tl.int1), 1.0, 0.0))
    r52_value = r52_value.to(tl.float32)
    r52_value = tl.broadcast_to(r52_value, [$(rows)])
    tl.store($(candidate_vmul_16_ptr) + r52_z, r52_value)
  }

theorem source_exact : StageSources.candidateStages[52]! = (source 512).surfaceBody := rfl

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
    (readFit0 : 16 ≤ b "candidate_vmul_15")
    (readFit1 : 32 ≤ b "candidate_vbitwise_not_1")
    (fit : rows ≤ 512) (out : rows ≤ b "candidate_vmul_16") :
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
    | exact readFit1
    | apply Nat.lt_of_lt_of_le _ readFit0
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | apply Nat.lt_of_lt_of_le _ readFit1
      first
      | omega
      | split <;> omega
      | simp only [Int.tmod_def] <;> split <;> omega
    | exact out
    | omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (q : RegionName) (off : Nat) (outside : q ≠ "candidate_vmul_16" ∨ rows ≤ off) :
    (evaluate rest rows s).val.mem q off = s.mem q off := by
  simp only [evaluate]
  try rw [singleton_scatter_zero]
  exact dense_frame rows "candidate_vmul_16" _ _ q off outside

#axiomsClean source_exact
#axiomsClean safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Backward.Candidate52
