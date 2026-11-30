import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Pointwise.At941

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
noncomputable abbrev body := Kernels.candidate.surfaceBody
noncomputable abbrev limits := BufferBounds.bounds
open local_mla_fa4_te_rope_cp_absorb_fwd.BuildPositions (signed_remainder)

noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
attribute [local irreducible] TileShape.allIndices List.finRange


namespace At941

private def port_candidate_vbmm_19  : RegionName := "candidate_vbmm_19"
private def port_candidate_vmm_15  : RegionName := "candidate_vmm_15"
private def port_candidate_vadd_18  : RegionName := "candidate_vadd_18"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_19 := port_candidate_vbmm_19
  let port_candidate_vmm_15 := port_candidate_vmm_15
  let port_candidate_vadd_18 := port_candidate_vadd_18
  triton {
    r179_z = tl.arange($(n))
    r179_value = (tl.load($(port_candidate_vbmm_19) + ((((r179_z / $(1024)) % $(8)) * $(1024)) + (((r179_z / $(32)) % $(32)) * $(32)) + (r179_z % $(32))), dtype=tl.float32) + tl.load($(port_candidate_vmm_15) + ((((r179_z / $(1024)) % $(8)) * $(1024)) + (((r179_z / $(32)) % $(32)) * $(32)) + (r179_z % $(32))), dtype=tl.float32))
    r179_value = r179_value.to(tl.float32)
    r179_value = tl.broadcast_to(r179_value, [$(n)])
    tl.store($(port_candidate_vadd_18) + r179_z, r179_value)
  }

private theorem exact_source  : (code 8192).surfaceBody = slice body 941 5 := by
  rfl

def evaluate (M : Algebra Word) (n : Nat)  (s : State Word) :
    {t : State Word // run (model M) (code n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real]
  try rfl

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 8192)
    (in0 : 8192 ≤ limits (port_candidate_vbmm_19)) (in1 : 8192 ≤ limits (port_candidate_vmm_15)) (out : n ≤ limits (port_candidate_vadd_18)) :
    Safety.traceSafeList (model M) limits (code n).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    IntegerExpr.sameShape, Option.bind, Option.map, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat, sum_fp32, sum_real, max_fp32, max_real, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    try intro j
    try have hi := i.isLt
    try have hj := j.isLt
    first
    | first | exact i.isLt.trans_le out | exact Nat.lt_of_lt_of_le (by omega) out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 941 5) s t := by
  let t := evaluate M 8192 s
  exact ⟨t.val, pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word)  (s : State Word) :
    Trace (model M) limits (slice body 941 5) s (evaluate M 8192 s).val := by
  let t := evaluate M 8192 s
  exact pin ⟨t.property, safe M 8192 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

#axiomsClean evaluate_trace

end At941

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Pointwise.At941
