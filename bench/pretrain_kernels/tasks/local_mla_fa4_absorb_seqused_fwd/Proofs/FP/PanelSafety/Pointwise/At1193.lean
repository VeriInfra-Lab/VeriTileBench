import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Proofs.FP.BufferBounds
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_seqused_fwd.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Pointwise.At1193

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


namespace At1193

private def port_candidate_vbmm_2  : RegionName := "candidate_vbmm_2"
private def port_candidate_vbmm_5  : RegionName := "candidate_vbmm_5"
private def port_candidate_vbmm_8  : RegionName := "candidate_vbmm_8"
private def port_candidate_vbmm_11  : RegionName := "candidate_vbmm_11"
private def port_candidate_vbmm_14  : RegionName := "candidate_vbmm_14"
private def port_candidate_vbmm_17  : RegionName := "candidate_vbmm_17"
private def port_candidate_vbmm_20  : RegionName := "candidate_vbmm_20"
private def port_candidate_vbmm_23  : RegionName := "candidate_vbmm_23"
private def port_candidate_vbmm_26  : RegionName := "candidate_vbmm_26"
private def port_candidate_vcat_17  : RegionName := "candidate_vcat_17"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_2 := port_candidate_vbmm_2
  let port_candidate_vbmm_5 := port_candidate_vbmm_5
  let port_candidate_vbmm_8 := port_candidate_vbmm_8
  let port_candidate_vbmm_11 := port_candidate_vbmm_11
  let port_candidate_vbmm_14 := port_candidate_vbmm_14
  let port_candidate_vbmm_17 := port_candidate_vbmm_17
  let port_candidate_vbmm_20 := port_candidate_vbmm_20
  let port_candidate_vbmm_23 := port_candidate_vbmm_23
  let port_candidate_vbmm_26 := port_candidate_vbmm_26
  let port_candidate_vcat_17 := port_candidate_vcat_17
  triton {
    r226_z = tl.arange($(n))
    r226_value = tl.where(((r226_z / $(1024)) % $(288)) < $(32), tl.load($(port_candidate_vbmm_2) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(0)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(64), tl.load($(port_candidate_vbmm_5) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(32)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(96), tl.load($(port_candidate_vbmm_8) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(64)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(128), tl.load($(port_candidate_vbmm_11) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(96)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(160), tl.load($(port_candidate_vbmm_14) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(128)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(192), tl.load($(port_candidate_vbmm_17) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(160)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(224), tl.load($(port_candidate_vbmm_20) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(192)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.where(((r226_z / $(1024)) % $(288)) < $(256), tl.load($(port_candidate_vbmm_23) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(224)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vbmm_26) + ((((r226_z / $(128)) % $(8)) * $(4096)) + (((((r226_z / $(1024)) % $(288)) - $(256)) % $(32)) * $(128)) + (r226_z % $(128))), dtype=tl.bfloat16)))))))))
    r226_value = r226_value.to(tl.bfloat16)
    r226_value = tl.broadcast_to(r226_value, [$(n)])
    tl.store($(port_candidate_vcat_17) + r226_z, r226_value)
  }

private theorem exact_source  : (code 294912).surfaceBody = slice body 1193 5 := by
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
    (in0 : 32768 ≤ limits (port_candidate_vbmm_2)) (in1 : 32768 ≤ limits (port_candidate_vbmm_5)) (in2 : 32768 ≤ limits (port_candidate_vbmm_8)) (in3 : 32768 ≤ limits (port_candidate_vbmm_11)) (in4 : 32768 ≤ limits (port_candidate_vbmm_14)) (in5 : 32768 ≤ limits (port_candidate_vbmm_17)) (in6 : 32768 ≤ limits (port_candidate_vbmm_20)) (in7 : 32768 ≤ limits (port_candidate_vbmm_23)) (in8 : 32768 ≤ limits (port_candidate_vbmm_26)) (out : n ≤ limits (port_candidate_vcat_17)) :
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
    ∃ t, Trace (model M) limits (slice body 1193 5) s t := by
  let t := evaluate M 294912 s
  exact ⟨t.val, pin ⟨t.property, safe M 294912 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

attribute [local irreducible] evaluate in
theorem evaluate_trace (M : Algebra Word)  (s : State Word) :
    Trace (model M) limits (slice body 1193 5) s (evaluate M 294912 s).val := by
  let t := evaluate M 294912 s
  exact pin ⟨t.property, safe M 294912 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)

#axiomsClean evaluate_trace

end At1193

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_seqused_fwd.PanelSafety.Pointwise.At1193
