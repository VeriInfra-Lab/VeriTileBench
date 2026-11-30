import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_dx.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_dsink.Proofs.FP.CandidateLogSumExp
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreTrace

open VeriTile Triton FP.Structural RegisterRenaming
open VeriTile.Triton.FP.PermutePair (Word plus16)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)
open local_mla_fa4_hd256_absorb_sink_dsink.CandidateLogSumExp (backend)
open local_mla_fa4_absorb_sink_dsink.CandidateLogWord (withLog)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 6100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

abbrev size := 131072
abbrev nan := FP.Value.qNaN .bf16
def sumCode (rows : Nat) : ComputeKernel :=
  let dk : RegionName := "vmm_7"
  let dq : RegionName := "vmm_9"
  let combined : RegionName := "vadd_15"
  triton {
    r125_z = tl.arange($(rows))
    r125_value = (tl.load($(dk) + ((((r125_z / $(65536)) % $(2)) * $(65536)) + (((r125_z / $(512)) % $(128)) * $(512)) + (r125_z % $(512))), dtype=tl.bfloat16) + tl.load($(dq) + ((((r125_z / $(65536)) % $(2)) * $(65536)) + (((r125_z / $(512)) % $(128)) * $(512)) + (r125_z % $(512))), dtype=tl.bfloat16))
    r125_value = r125_value.to(tl.bfloat16)
    r125_value = tl.broadcast_to(r125_value, [$(rows)])
    tl.store($(combined) + r125_z, r125_value)
  }

def storeCode (rows : Nat) : ComputeKernel :=
  let combined : RegionName := "vadd_15"
  let out : RegionName := "out"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(combined) + ((((z / $(65536)) % $(2)) * $(65536)) + (((z / $(512)) % $(128)) * $(512)) + (z % $(512))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out) + z, value)
  }

def evaluateSum (M : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run M (sumCode rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [sumCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

def evaluateStore (M : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run M (storeCode rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [storeCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe_sum (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (lfit : size ≤ b "vmm_7") (rfit : size ≤ b "vmm_9") (out : rows ≤ b "vadd_15") :
    Safety.traceSafeList M b (sumCode rows).surfaceBody s := by
  simp [sumCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    first
    | exact i.isLt.trans_le out
    | apply Nat.lt_of_lt_of_le _ lfit; unfold size; omega
    | apply Nat.lt_of_lt_of_le _ rfit; unfold size; omega

private theorem safe_store (M : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (readable : size ≤ b "vadd_15") (writeable : rows ≤ b "out") :
    Safety.traceSafeList M b (storeCode rows).surfaceBody s := by
  simp [storeCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    try intro i
    first | exact i.isLt.trans_le writeable | apply Nat.lt_of_lt_of_le _ readable; unfold size; omega

def part (M : Algebra Word) (b : RegionName → Nat) (s : State Word)
    (lfit : size ≤ b "vmm_7") (rfit : size ≤ b "vmm_9") (middle : size ≤ b "vadd_15") (last : size ≤ b "out") :
    {t : State Word // Trace M b ((sumCode size).surfaceBody ++ (storeCode size).surfaceBody) s t} := by
  let a := evaluateSum M size s
  let t := evaluateStore M size a.val
  have first : Trace M b (sumCode size).surfaceBody s a.val := ⟨a.property, safe_sum M size s b lfit rfit middle⟩
  have second : Trace M b (storeCode size).surfaceBody a.val t.val := ⟨t.property, safe_store M size a.val b middle last⟩
  exact ⟨t.val, first.concat second⟩


#axiomsClean part
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_dx.OutputStoreTrace
