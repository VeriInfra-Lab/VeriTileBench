import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_absorb_fwd.Proofs.FP.BuildPositions
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Proofs.FP.ProjectionSource
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice731

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open ReferenceSource (limits)
open local_mla_fa4_te_rope_cp_absorb_fwd.ReferenceSource (slice)
open ProjectionSource (body)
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


namespace At758

private def port_candidate_vbmm_18  : RegionName := "candidate_vbmm_18"
private def port_candidate_vindex_2  : RegionName := "candidate_vindex_2"
private def port_candidate_vcat_13  : RegionName := "candidate_vcat_13"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vbmm_18 := port_candidate_vbmm_18
  let port_candidate_vindex_2 := port_candidate_vindex_2
  let port_candidate_vcat_13 := port_candidate_vcat_13
  triton {
    r148_z = tl.arange($(n))
    r148_value = tl.where((r148_z % $(192)) < $(128), tl.load($(port_candidate_vbmm_18) + ((((((((r148_z / $(1536)) % $(128)) * $(1024)) + (((r148_z / $(192)) % $(8)) * $(128)) + ((r148_z % $(192)) - $(0))) / $(1024)) % $(128)) * $(1024)) + (((((((r148_z / $(1536)) % $(128)) * $(1024)) + (((r148_z / $(192)) % $(8)) * $(128)) + ((r148_z % $(192)) - $(0))) / $(128)) % $(8)) * $(128)) + (((((r148_z / $(1536)) % $(128)) * $(1024)) + (((r148_z / $(192)) % $(8)) * $(128)) + ((r148_z % $(192)) - $(0))) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vindex_2) + ((((r148_z / $(1536)) % $(128)) * $(320)) + ((((r148_z % $(192)) - $(128)) + $(256)) % $(320))), dtype=tl.bfloat16))
    r148_value = r148_value.to(tl.bfloat16)
    r148_value = tl.broadcast_to(r148_value, [$(n)])
    tl.store($(port_candidate_vcat_13) + r148_z, r148_value)
  }

private theorem exact_source  : (code 196608).surfaceBody = slice body 758 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 196608)
    (in0 : 131072 ≤ limits (port_candidate_vbmm_18)) (in1 : 40960 ≤ limits (port_candidate_vindex_2)) (out : n ≤ limits (port_candidate_vcat_13)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 758 5) s t := by
  let t := evaluate M 196608 s
  exact ⟨t.val, pin ⟨t.property, safe M 196608 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At758

namespace At763

private def port_candidate_vcat_12  : RegionName := "candidate_vcat_12"
private def port_candidate_vto_copy_47  : RegionName := "candidate_vto_copy_47"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_12 := port_candidate_vcat_12
  let port_candidate_vto_copy_47 := port_candidate_vto_copy_47
  triton {
    r149_z = tl.arange($(n))
    r149_value = tl.load($(port_candidate_vcat_12) + ((((r149_z / $(192)) % $(12)) * $(1536)) + (((r149_z / $(2304)) % $(8)) * $(192)) + (r149_z % $(192))), dtype=tl.bfloat16)
    r149_value = r149_value.to(tl.float32)
    r149_value = tl.broadcast_to(r149_value, [$(n)])
    tl.store($(port_candidate_vto_copy_47) + r149_z, r149_value)
  }

private theorem exact_source  : (code 18432).surfaceBody = slice body 763 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 18432)
    (in0 : 49152 ≤ limits (port_candidate_vcat_12)) (out : n ≤ limits (port_candidate_vto_copy_47)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 763 5) s t := by
  let t := evaluate M 18432 s
  exact ⟨t.val, pin ⟨t.property, safe M 18432 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At763

namespace At768

private def port_candidate_vcat_13  : RegionName := "candidate_vcat_13"
private def port_candidate_vto_copy_48  : RegionName := "candidate_vto_copy_48"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vcat_13 := port_candidate_vcat_13
  let port_candidate_vto_copy_48 := port_candidate_vto_copy_48
  triton {
    r150_z = tl.arange($(n))
    r150_value = tl.load($(port_candidate_vcat_13) + ((((r150_z / $(192)) % $(24)) * $(1536)) + (((r150_z / $(4608)) % $(8)) * $(192)) + (r150_z % $(192))), dtype=tl.bfloat16)
    r150_value = r150_value.to(tl.float32)
    r150_value = tl.broadcast_to(r150_value, [$(n)])
    tl.store($(port_candidate_vto_copy_48) + r150_z, r150_value)
  }

private theorem exact_source  : (code 36864).surfaceBody = slice body 768 5 := by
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

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 36864)
    (in0 : 196608 ≤ limits (port_candidate_vcat_13)) (out : n ≤ limits (port_candidate_vto_copy_48)) :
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
    | exact i.isLt.trans_le out
    | refine Nat.lt_of_lt_of_le ?_ in0
      first | omega | split <;> omega | simp only [signed_remainder, Int.tmod_def] <;> split <;> omega

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 768 5) s t := by
  let t := evaluate M 36864 s
  exact ⟨t.val, pin ⟨t.property, safe M 36864 s (by decide) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At768

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice731
