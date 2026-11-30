import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.StageSources
import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.CounterexampleInputs
import bench.pretrain_kernels.tasks.local_grad_norm_foreach_vs_loop.Proofs.FP.Model

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Ratio

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word store32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open VeriTile.Triton.FP.MaskedSeqAuxBackward (integerWord cast_real_identity)
open VeriTile.Bench.PretrainKernels.local_grad_norm_foreach_vs_loop.SourceGraph (singleton_scatter_zero)
open CounterexampleInputs (model)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 11000000
set_option linter.unusedSimpArgs false

def source : ComputeKernel :=
  let numerator : RegionName := "vmul_9"
  let divisor : RegionName := "vclamp_min_2"
  let output : RegionName := "vdiv_4"
  triton {
    r42_z = tl.arange($(1))
    r42_value = (tl.toReal(tl.load($(numerator) + $(0), dtype=tl.int64)) / tl.toReal(tl.load($(divisor) + $(0), dtype=tl.int64)))
    r42_value = r42_value.to(tl.float32)
    r42_value = tl.broadcast_to(r42_value, [$(1)])
    tl.store($(output) + r42_z, r42_value)
  }

theorem original_source : StageSources.originalStages[42]! = source.surfaceBody := rfl

def evaluate (rest : Algebra Word) (s : State Word) :
    {t : State Word // run (model rest) source.surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs, ofFloat, toFloat]
  rfl

theorem safe (rest : Algebra Word) (s : State Word) (bounds : RegionName → Nat)
    (numerator : 1 ≤ bounds "vmul_9") (divisor : 1 ≤ bounds "vclamp_min_2")
    (output : 1 ≤ bounds "vdiv_4") :
    Safety.traceSafeList (model rest) bounds source.surfaceBody s := by
  simp [source, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, bop, store, Region.cast, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs, ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive]
  exact ⟨⟨numerator, divisor⟩, output⟩

theorem frame (rest : Algebra Word) (s : State Word) (region : RegionName) (offset : Nat)
    (outside : region ≠ "vdiv_4" ∨ 1 ≤ offset) :
    (evaluate rest s).val.mem region offset = s.mem region offset := by
  simp only [evaluate]
  rw [singleton_scatter_zero]
  exact FP.DenseRoundtrip.dense_frame 1 "vdiv_4" _ _ region offset outside

theorem readback (rest : Algebra Word) (s : State Word)
    (numerator : s.mem "vmul_9" 0 = Cell.mk .int 16)
    (divisor : s.mem "vclamp_min_2" 0 = Cell.mk .int 18) :
    (evaluate rest s).val.mem "vdiv_4" 0 =
      Cell.mk .real (store32 (CounterexampleWords.fp32 (8 / 9))) := by
  simp only [evaluate]
  rw [singleton_scatter_zero, FP.PointwiseScratch.dense_at 1 "vdiv_4" _ _ _ (by decide)]
  simp only [numerator, divisor, Cell.read_same]
  rw [cast_real_identity rest]
  change Cell.mk .real (store32 (FP.div .ieeeValue (integerWord 16).f32 (integerWord 18).f32)) = _
  have word : FP.div .ieeeValue (integerWord 16).f32 (integerWord 18).f32 =
      CounterexampleWords.fp32 (8 / 9) := by decide +kernel
  rw [word]

theorem execute (rest : Algebra Word) (s : State Word) (bounds : RegionName → Nat)
    (left : 1 ≤ bounds "vmul_9") (right : 1 ≤ bounds "vclamp_min_2") (out : 1 ≤ bounds "vdiv_4")
    (numerator : s.mem "vmul_9" 0 = Cell.mk .int 16)
    (divisor : s.mem "vclamp_min_2" 0 = Cell.mk .int 18) :
    ∃ t, Trace (model rest) bounds StageSources.originalStages[42]! s t ∧
      t.mem "vdiv_4" 0 = Cell.mk .real (store32 (CounterexampleWords.fp32 (8 / 9))) ∧
      ∀ (q : RegionName) i, q ≠ "vdiv_4" ∨ 1 ≤ i → t.mem q i = s.mem q i := by
  rw [original_source]
  exact ⟨(evaluate rest s).val, ⟨(evaluate rest s).property, safe rest s bounds left right out⟩,
    readback rest s numerator divisor, frame rest s⟩

#axiomsClean original_source
#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.Ratio
