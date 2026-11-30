import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At1040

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


namespace At1040

private def port_candidate_vcat_10  : RegionName := "candidate_vcat_10"
private def port_candidate_vcat_13  : RegionName := "candidate_vcat_13"
private def port_candidate_vcat_16  : RegionName := "candidate_vcat_16"
private def port_candidate_vcat_19  : RegionName := "candidate_vcat_19"
private def port_candidate_vcat_22  : RegionName := "candidate_vcat_22"
private def port_candidate_vcat_25  : RegionName := "candidate_vcat_25"
private def port_candidate_vcat_28  : RegionName := "candidate_vcat_28"
private def port_candidate_vcat_31  : RegionName := "candidate_vcat_31"
private def port_candidate_vcat_34  : RegionName := "candidate_vcat_34"
private def port_candidate_vcat_35  : RegionName := "candidate_vcat_35"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_10 := port_candidate_vcat_10
  let port_candidate_vcat_13 := port_candidate_vcat_13
  let port_candidate_vcat_16 := port_candidate_vcat_16
  let port_candidate_vcat_19 := port_candidate_vcat_19
  let port_candidate_vcat_22 := port_candidate_vcat_22
  let port_candidate_vcat_25 := port_candidate_vcat_25
  let port_candidate_vcat_28 := port_candidate_vcat_28
  let port_candidate_vcat_31 := port_candidate_vcat_31
  let port_candidate_vcat_34 := port_candidate_vcat_34
  let port_candidate_vcat_35 := port_candidate_vcat_35
  triton {
    r208_z = tl.arange($(n))
    r208_value = tl.where(((r208_z / $(1024)) % $(288)) < $(32), tl.load($(port_candidate_vcat_10) + ((((((r208_z / $(1024)) % $(288)) - $(0)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(64), tl.load($(port_candidate_vcat_13) + ((((((r208_z / $(1024)) % $(288)) - $(32)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(96), tl.load($(port_candidate_vcat_16) + ((((((r208_z / $(1024)) % $(288)) - $(64)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(128), tl.load($(port_candidate_vcat_19) + ((((((r208_z / $(1024)) % $(288)) - $(96)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(160), tl.load($(port_candidate_vcat_22) + ((((((r208_z / $(1024)) % $(288)) - $(128)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(192), tl.load($(port_candidate_vcat_25) + ((((((r208_z / $(1024)) % $(288)) - $(160)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(224), tl.load($(port_candidate_vcat_28) + ((((((r208_z / $(1024)) % $(288)) - $(192)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.where(((r208_z / $(1024)) % $(288)) < $(256), tl.load($(port_candidate_vcat_31) + ((((((r208_z / $(1024)) % $(288)) - $(224)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vcat_34) + ((((((r208_z / $(1024)) % $(288)) - $(256)) % $(32)) * $(1024)) + (((r208_z / $(128)) % $(8)) * $(128)) + (r208_z % $(128))), dtype=tl.bfloat16)))))))))
    r208_value = r208_value.to(tl.bfloat16)
    r208_value = tl.broadcast_to(r208_value, [$(n)])
    tl.store($(port_candidate_vcat_35) + r208_z, r208_value)
  }

private theorem exact_source  : (code 294912).surfaceBody = slice body 1040 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 294912)
    (in0 : 32768 ≤ limits (port_candidate_vcat_10)) (in1 : 32768 ≤ limits (port_candidate_vcat_13)) (in2 : 32768 ≤ limits (port_candidate_vcat_16)) (in3 : 32768 ≤ limits (port_candidate_vcat_19)) (in4 : 32768 ≤ limits (port_candidate_vcat_22)) (in5 : 32768 ≤ limits (port_candidate_vcat_25)) (in6 : 32768 ≤ limits (port_candidate_vcat_28)) (in7 : 32768 ≤ limits (port_candidate_vcat_31)) (in8 : 32768 ≤ limits (port_candidate_vcat_34)) (out : n ≤ limits (port_candidate_vcat_35)) :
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
    | refine Nat.lt_of_lt_of_le ?_ in2
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in3
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in4
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in5
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in6
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in7
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in8
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 1040 5) s t := by
  let t := evaluate M 294912 s
  exact ⟨t.val, pin ⟨t.property, safe M 294912 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word)  (s : State Word) :
    Trace (model M) limits (slice body 1040 5) s (evaluate M 294912 s).val := by
  let t := evaluate M 294912 s
  exact pin ⟨t.property, safe M 294912 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

#axiomsClean evaluate_trace

end At1040

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_nonabsorb_seqused_fwd.PanelSafety.Pointwise.At1040
