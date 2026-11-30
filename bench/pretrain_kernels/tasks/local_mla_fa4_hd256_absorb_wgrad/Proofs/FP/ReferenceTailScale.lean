import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_absorb_sink_wgrad.Proofs.FP.ReferenceProbabilities
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceTailScale

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_hd256_absorb_sink_wgrad.ReferenceProbabilities (arithmetic)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def code (width : Nat) : ComputeKernel :=
  let vto_copy_24 : RegionName := "vto_copy_24"
  let vmul_20 : RegionName := "vmul_20"
  triton {
    r66_z = tl.arange($(width))
    r66_value = (tl.load($(vto_copy_24) + ((((r66_z / $(131072)) % $(2)) * $(131072)) + (((r66_z / $(16384)) % $(8)) * $(16384)) + (((r66_z / $(128)) % $(128)) * $(128)) + (r66_z % $(128))), dtype=tl.bfloat16) * tl.cast(0.0625, tl.bfloat16))
    r66_value = r66_value.to(tl.bfloat16)
    r66_value = tl.broadcast_to(r66_value, [$(width)])
    tl.store($(vmul_20) + r66_z, r66_value)
  }

private theorem source :
    (code 262144).surfaceBody = (Kernels.original.surfaceBody.drop 354).take 5 := rfl

private def evaluate (rest : Algebra Word) (width : Nat) (s : State Word) :
    {t : State Word // run (arithmetic rest) (code width).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safety (rest : Algebra Word) (width : Nat) (s : State Word) (b : RegionName → Nat)
    (reads : 262144 ≤ b "vto_copy_24") (writes : width ≤ b "vmul_20") :
    Safety.traceSafeList (arithmetic rest) b (code width).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim,
    ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute,
    Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first | exact i.isLt.trans_le writes | exact Nat.lt_of_lt_of_le (by omega) reads

private theorem first (rest : Algebra Word) (width : Nat) (s : State Word)
    (live : 0 < width) (known : s.mem "vto_copy_24" 0 = nan) :
    (evaluate rest width s).val.mem "vmul_20" 0 = nan := by
  simp only [evaluate]
  rw [dense_at width "vmul_20" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have address : 0 / 131072 % 2 * 131072 + 0 / 16384 % 8 * 16384 +
      0 / 128 % 128 * 128 + 0 % 128 = 0 := by decide
  rw [address, known, read_bf]
  rfl

attribute [local irreducible] evaluate in
private theorem execute_at (rest : Algebra Word) (width : Nat) (s : State Word)
    (live : 0 < width) (writes : width ≤ limits "vmul_20") (known : s.mem "vto_copy_24" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits (code width).surfaceBody s t ∧ t.mem "vmul_20" 0 = nan := by
  let t := evaluate rest width s
  exact ⟨t.val, ⟨t.property, safety rest width s limits (by decide +kernel) writes⟩,
    first rest width s live known⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vto_copy_24" 0 = nan) :
    ∃ t, Trace (arithmetic rest) limits ((Kernels.original.surfaceBody.drop 354).take 5) s t ∧
      t.mem "vmul_20" 0 = nan := by
  obtain ⟨t, ran, word⟩ := execute_at rest 262144 s (by decide) (by decide +kernel) known
  exact ⟨t, pin ran source, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_absorb_wgrad.ReferenceTailScale
