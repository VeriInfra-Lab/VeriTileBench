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


namespace At753

private def port_candidate_vmm_1  : RegionName := "candidate_vmm_1"
private def port_candidate_vadd_6  : RegionName := "candidate_vadd_6"
private def port_candidate_vcat_12  : RegionName := "candidate_vcat_12"

private def code (n : Nat)  : ComputeKernel :=
  let port_candidate_vmm_1 := port_candidate_vmm_1
  let port_candidate_vadd_6 := port_candidate_vadd_6
  let port_candidate_vcat_12 := port_candidate_vcat_12
  triton {
    r147_z = tl.arange($(n))
    r147_value = tl.where((r147_z % $(192)) < $(128), tl.load($(port_candidate_vmm_1) + ((((((((r147_z / $(1536)) % $(32)) * $(1024)) + (((r147_z / $(192)) % $(8)) * $(128)) + ((r147_z % $(192)) - $(0)) + $(65536)) / $(1024)) % $(128)) * $(1536)) + (((((((r147_z / $(1536)) % $(32)) * $(1024)) + (((r147_z / $(192)) % $(8)) * $(128)) + ((r147_z % $(192)) - $(0)) + $(65536)) / $(128)) % $(8)) * $(192)) + (((((r147_z / $(1536)) % $(32)) * $(1024)) + (((r147_z / $(192)) % $(8)) * $(128)) + ((r147_z % $(192)) - $(0)) + $(65536)) % $(128))), dtype=tl.bfloat16), tl.load($(port_candidate_vadd_6) + ((((((((r147_z / $(1536)) % $(32)) * $(512)) + (((r147_z / $(192)) % $(8)) * $(64)) + ((r147_z % $(192)) - $(128)) + $(32768)) / $(512)) % $(128)) * $(512)) + (((((((r147_z / $(1536)) % $(32)) * $(512)) + (((r147_z / $(192)) % $(8)) * $(64)) + ((r147_z % $(192)) - $(128)) + $(32768)) / $(64)) % $(8)) * $(64)) + (((((r147_z / $(1536)) % $(32)) * $(512)) + (((r147_z / $(192)) % $(8)) * $(64)) + ((r147_z % $(192)) - $(128)) + $(32768)) % $(64))), dtype=tl.bfloat16))
    r147_value = r147_value.to(tl.bfloat16)
    r147_value = tl.broadcast_to(r147_value, [$(n)])
    tl.store($(port_candidate_vcat_12) + r147_z, r147_value)
  }

private theorem exact_source  : (code 49152).surfaceBody = slice body 753 5 := by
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

private theorem latent_address (x : Nat) :
    x / 1024 % 128 * 1536 + x / 128 % 8 * 192 + x % 128 < 196608 := by
  have row := Nat.mod_lt (x / 1024) (by decide : 0 < 128)
  have head := Nat.mod_lt (x / 128) (by decide : 0 < 8)
  have lane := Nat.mod_lt x (by decide : 0 < 128)
  omega

private theorem rotary_address (x : Nat) :
    x / 512 % 128 * 512 + x / 64 % 8 * 64 + x % 64 < 65536 := by
  have row := Nat.mod_lt (x / 512) (by decide : 0 < 128)
  have head := Nat.mod_lt (x / 64) (by decide : 0 < 8)
  have lane := Nat.mod_lt x (by decide : 0 < 64)
  omega

private theorem safe (M : Algebra Word) (n : Nat)  (s : State Word) (fits : n ≤ 49152)
    (in0 : 196608 ≤ limits (port_candidate_vmm_1)) (in1 : 65536 ≤ limits (port_candidate_vadd_6)) (out : n ≤ limits (port_candidate_vcat_12)) :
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
      first | apply latent_address | (simp only [signed_remainder, Int.tmod_def]; apply latent_address)
    | refine Nat.lt_of_lt_of_le ?_ in1
      first | apply rotary_address | (simp only [signed_remainder, Int.tmod_def]; apply rotary_address)

attribute [local irreducible] evaluate in
theorem execute (M : Algebra Word)  (s : State Word) :
    ∃ t, Trace (model M) limits (slice body 753 5) s t := by
  let t := evaluate M 49152 s
  exact ⟨t.val, pin ⟨t.property, safe M 49152 s (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩ (exact_source)⟩

#axiomsClean execute

end At753
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_cp_nonabsorb_fwd.Pointwise.Slice731
