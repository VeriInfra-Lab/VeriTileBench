import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.SourceLayout
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.SoftmaxAlgebra
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.MaskWords
import bench.support.FP.DenseRoundtrip
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_fa4_mla_prefill.Proofs.FP.SoftmaxRow
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateScoreSoftmax

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.PermuteProbabilityPair (zero32)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (rows : Nat) : ComputeKernel :=
  let candidate_vmasked_fill_ptr : RegionName := "candidate_vmasked_fill"
  let candidate_vsoftmax_ptr : RegionName := "candidate_vsoftmax"
  triton {
    r73_z = tl.arange($(rows))
    r73_lane = tl.arange($(48))
    r73_row_values = tl.load($(candidate_vmasked_fill_ptr) + ((((r73_z[:, None] / $(2304)) % $(8)) * $(2304)) + (((r73_z[:, None] / $(48)) % $(48)) * $(48)) + (r73_lane[None, :] % $(48))), dtype=tl.float32)
    r73_maximum = tl.max(r73_row_values, axis=1, keep_dims=true)
    r73_weights = tl.exp(r73_row_values - r73_maximum)
    r73_total = tl.sum(r73_weights, axis=1)
    r73_maximum = tl.max(r73_row_values, axis=1)
    r73_value = tl.exp(tl.load($(candidate_vmasked_fill_ptr) + ((((r73_z / $(2304)) % $(8)) * $(2304)) + (((r73_z / $(48)) % $(48)) * $(48)) + (r73_z % $(48))), dtype=tl.float32) - r73_maximum) / r73_total
    r73_value = r73_value.to(tl.float32)
    r73_value = tl.broadcast_to(r73_value, [$(rows)])
    tl.store($(candidate_vsoftmax_ptr) + r73_z, r73_value)
  }

theorem source (shifted : Bool) :
    (code 18432).surfaceBody = ((SourceLayout.candidateBody shifted).drop 374).take 11 := by
  cases shifted <;> rfl

def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code rows).surfaceBody s=some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim]
  try rfl

theorem safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName→Nat)
    (read0 : 18432≤b "candidate_vmasked_fill") (fit : rows≤18432) (out : rows≤b "candidate_vsoftmax") :
    Safety.traceSafeList (model rest) b (code rows).surfaceBody s := by
  simp [code,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,natLe,natLt,numericEq,numericLe,numericLt,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,TileShape.dropInsertedIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,TileShape.axisDim,ofFloat,toFloat,
    sum_fp32,sum_real,max_fp32,max_real,TileShape.axisDim,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,
    Safety.safeOp.eq_def,Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive]
  repeat' constructor
  all_goals
    try intro j
    try intro k
    try have sized := j.isLt
    try have laneSized := k.isLt
    first
    | exact j.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ read0
      first | omega | split <;> omega | simp only [Int.tmod_def] <;> split <;> omega

theorem frame (rest : Algebra Word) (rows : Nat) (s : State Word)
    (r : RegionName) (i : Nat) (outside : r≠"candidate_vsoftmax" ∨ rows ≤ i) :
    (evaluate rest rows s).val.mem r i=s.mem r i := by
  simp only [evaluate]
  exact VeriTile.Triton.FP.DenseRoundtrip.dense_frame rows "candidate_vsoftmax" _ _ r i outside


#axiomsClean source
#axiomsClean safe
#axiomsClean frame

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_thd_absorb_fwd.CandidateScoreSoftmax
