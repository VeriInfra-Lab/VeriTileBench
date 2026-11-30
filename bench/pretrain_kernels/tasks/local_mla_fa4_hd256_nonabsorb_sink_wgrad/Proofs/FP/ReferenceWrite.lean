import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_sink_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWrite

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (model bf read_bf canonical_fp32_load)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)

noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def code (rows : Nat) : ComputeKernel :=
  let vmm_6 : RegionName := "vmm_6"
  let out : RegionName := "out"
  triton {
    z = tl.arange($(rows))
    value = tl.load($(vmm_6) + ((((z / $(256)) % $(3584)) * $(256)) + (z % $(256))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(rows)])
    tl.store($(out) + z, value)
  }

private def evaluate (rest : Algebra Word) (s : State Word) (rows : Nat) :
    {t : State Word // run (model rest) (code rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, canonical_fp32_load]
  try rfl

private theorem safe (rest : Algebra Word) (s : State Word) (rows : Nat)
    (bounds : RegionName → Nat) (readFit : 917504 ≤ bounds "vmm_6") (writeFit : rows ≤ bounds "out") :
    Safety.traceSafeList (model rest) bounds (code rows).surfaceBody s := by
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim, ofFloat, toFloat, canonical_fp32_load,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first
    | exact i.isLt.trans_le writeFit
    | exact Nat.lt_of_lt_of_le (by omega) readFit

private theorem source :
    (code 917504).surfaceBody = Kernels.original.surfaceBody.drop 396 := rfl

private theorem first_word (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows) (seen : s.mem "vmm_6" 0 = nan) :
    (evaluate rest s rows).val.mem "out" 0 = nan := by
  simp only [evaluate]
  rw [dense_at rows "out" _ _ 0 live]
  have address : 0 / 256 % 3584 * 256 + 0 % 256 = 0 := by decide +kernel
  simp only [Fin.val_mk, address]
  rw [seen, read_bf]
  try rfl

attribute [local irreducible] evaluate in
private theorem execute_at (rest : Algebra Word) (s : State Word) (rows : Nat)
    (live : 0 < rows) (reads : 917504 ≤ limits "vmm_6") (writes : rows ≤ limits "out")
    (seen : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (model rest) limits (code rows).surfaceBody s t ∧ t.mem "out" 0 = nan := by
  let t := evaluate rest s rows
  have ran : Trace (model rest) limits (code rows).surfaceBody s t.val :=
    ⟨t.property, safe rest s rows limits reads writes⟩
  exact ⟨t.val, ran, first_word rest s rows live seen⟩

private theorem read_fits : 917504 ≤ limits "vmm_6" := by decide +kernel
private theorem write_fits : 917504 ≤ limits "out" := by decide +kernel

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (seen : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (model rest) limits (Kernels.original.surfaceBody.drop 396) s t ∧ t.mem "out" 0 = nan := by
  obtain ⟨t, ran, output⟩ := execute_at rest s 917504 (by omega) read_fits write_fits seen
  exact ⟨t, pin ran source, output⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_sink_wgrad.ReferenceWrite
