import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.Proofs.FP.WitnessInput
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.support.FP.PointwiseScratch

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceStore

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (bf read_bf)
open VeriTile.Triton.FP.PointwiseScratch (dense_at)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend)

noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev limits := WitnessInput.bounds
private abbrev nan := bf (FP.Value.qNaN .bf16)

private def code (width : Nat) : ComputeKernel :=
  let vmm_6 : RegionName := "vmm_6"
  let out : RegionName := "out"
  triton {
    z = tl.arange($(width))
    value = tl.load($(vmm_6) + ((((z / $(256)) % $(3584)) * $(256)) + (z % $(256))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(width)])
    tl.store($(out) + z, value)
  }

private theorem source :
    (code 917504).surfaceBody = (Kernels.original.surfaceBody.drop 469).take 4 := rfl

private def evaluate (rest : Algebra Word) (width : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (code width).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [code, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLe, natLt, numericEq, numericLe, numericLt, bop, store,
    Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem safety (rest : Algebra Word) (width : Nat) (s : State Word) (b : RegionName → Nat)
    (reads : 917504 ≤ b "vmm_6") (writes : width ≤ b "out") :
    Safety.traceSafeList (backend rest) b (code width).surfaceBody s := by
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
    (live : 0 < width) (known : s.mem "vmm_6" 0 = nan) :
    (evaluate rest width s).val.mem "out" 0 = nan := by
  simp only [evaluate]
  rw [dense_at width "out" _ _ 0 live]
  simp only [bop, Broadcast.leftIndex, Broadcast.rightIndex, TileShape.dropInsertedIndex,
    integralMod, integralFloorDiv, numeric, natLt, natLe, numericEq, ofFloat, toFloat, Fin.val_mk]
  have address : 0 / 256 % 3584 * 256 + 0 % 256 = 0 := by decide
  rw [address, known, read_bf]
  rfl

attribute [local irreducible] evaluate in
private theorem execute_at (rest : Algebra Word) (width : Nat) (s : State Word)
    (live : 0 < width) (writes : width ≤ limits "out") (known : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) limits (code width).surfaceBody s t ∧ t.mem "out" 0 = nan := by
  let t := evaluate rest width s
  exact ⟨t.val, ⟨t.property, safety rest width s limits (by decide +kernel) writes⟩,
    first rest width s live known⟩

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (known : s.mem "vmm_6" 0 = nan) :
    ∃ t, Trace (backend rest) limits ((Kernels.original.surfaceBody.drop 469).take 4) s t ∧
      t.mem "out" 0 = nan := by
  obtain ⟨t, ran, word⟩ := execute_at rest 917504 s (by decide) (by decide +kernel) known
  exact ⟨t, pin ran source, word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_wgrad.ReferenceStore
