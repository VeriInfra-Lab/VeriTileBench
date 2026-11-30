import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At816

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


namespace At816

private def port_candidate_vbmm_24  : RegionName := "candidate_vbmm_24"
private def port_candidate_vcat_7  : RegionName := "candidate_vcat_7"
private def port_candidate_vcat_27  : RegionName := "candidate_vcat_27"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_24 := port_candidate_vbmm_24
  let port_candidate_vcat_7 := port_candidate_vcat_7
  let port_candidate_vcat_27 := port_candidate_vcat_27
  triton {
    r163_z = tl.arange($(n))
    r163_value = tl.where((r163_z % $(192)) < $(128), tl.load($(port_candidate_vbmm_24) + ((((((((r163_z / $(1536)) % $(96)) * $(1024)) + (((r163_z / $(192)) % $(8)) * $(128)) + ((r163_z % $(192)) - $(0))) / $(1024)) % $(96)) * $(1024)) + (((((((r163_z / $(1536)) % $(96)) * $(1024)) + (((r163_z / $(192)) % $(8)) * $(128)) + ((r163_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r163_z / $(1536)) % $(96)) * $(1024)) + (((r163_z / $(192)) % $(8)) * $(128)) + ((r163_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vcat_7) + ((((r163_z / $(1536)) % $(96)) * $(576)) + ((((r163_z % $(192)) - $(128)) + $(512)) % $(576)) + $(110592)), dtype=tl.bfloat16))
    r163_value = r163_value.to(tl.bfloat16)
    r163_value = tl.broadcast_to(r163_value, [$(n)])
    tl.store($(port_candidate_vcat_27) + r163_z, r163_value)
  }

private theorem exact_source  : (code 147456).surfaceBody = slice body 816 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 147456)
    (in0 : 98304 ≤ limits (port_candidate_vbmm_24)) (in1 : 165888 ≤ limits (port_candidate_vcat_7)) (out : n ≤ limits (port_candidate_vcat_27)) :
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
    ∃ t, Trace (model M) limits (slice body 816 5) s t := by
  let t := evaluate M 147456 s
  exact ⟨t.val, pin ⟨t.property, safe M 147456 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word)  (s : State Word) :
    Trace (model M) limits (slice body 816 5) s (evaluate M 147456 s).val := by
  let t := evaluate M 147456 s
  exact pin ⟨t.property, safe M 147456 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

#axiomsClean evaluate_trace

end At816

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At816
