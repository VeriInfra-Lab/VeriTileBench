import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Kernels
import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_fwd.Proofs.FP.Literals
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientStore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf model read_bf)
open VeriTile.Triton.FP.StableTopKScratch (Trace)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] List.finRange TileShape.allIndices

def code (source : RegionName) (rows : Nat) : ComputeKernel :=
  let out : RegionName := "out"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(source) + ((((z / $(1024)) % $(512)) * $(1024)) + (z % $(1024))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out) + z, value)
  }

theorem original_code : (code "vmm_5" 524288).surfaceBody =
    (Kernels.original.surfaceBody.drop 320).take 4 := rfl

theorem candidate_code : (code "candidate_vmm_8" 524288).surfaceBody =
    (Kernels.candidate.surfaceBody.drop 433).take 4 := rfl

private def evaluate (rest : Algebra Word) (source : RegionName) (rows : Nat) (s : State Word) :
    {t : State Word // run (model rest) (code source rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safe (rest : Algebra Word) (source : RegionName) (rows : Nat) (s : State Word)
    (b : RegionName → Nat) (read : 524288 ≤ b source) (out : rows ≤ b "out") :
    Safety.traceSafeList (model rest) b (code source rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex, Option.bind,
    State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro lane
    first
    | exact lane.isLt.trans_le out
    | exact (by omega : lane.val / 1024 % 512 * 1024 + lane.val % 1024 < 524288).trans_le read

private theorem first_word (rest : Algebra Word) (source : RegionName) (rows : Nat)
    (s : State Word) (value : FP.Value .bf16) (input : s.mem source 0 = bf value)
    (positive : 0 < rows) :
    (evaluate rest source rows s).val.mem "out" 0 = bf value := by
  simp only [evaluate]
  rw [VeriTile.Triton.FP.PointwiseScratch.dense_at rows "out" _ _ 0 positive]
  rw [show (0 / 1024 % 512 * 1024 + 0 % 1024 : Nat) = 0 by decide, input, read_bf]
  rfl

attribute [local irreducible] evaluate in
theorem execute (rest : Algebra Word) (source : RegionName) (rows : Nat)
    (s : State Word) (b : RegionName → Nat) (value : FP.Value .bf16)
    (read : 524288 ≤ b source) (out : rows ≤ b "out")
    (input : s.mem source 0 = bf value) (positive : 0 < rows) :
    ∃ t, Trace (model rest) b (code source rows).surfaceBody s t ∧ t.mem "out" 0 = bf value := by
  let t := evaluate rest source rows s
  exact ⟨t.val, ⟨t.property, safe rest source rows s b read out⟩,
    first_word rest source rows s value input positive⟩

#axiomsClean original_code
#axiomsClean candidate_code
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_absorb_bi_linear_o_wgrad.GradientStore
