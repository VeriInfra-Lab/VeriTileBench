import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceGradientProjection
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceValueAdjoint
import bench.pretrain_kernels.tasks.local_mla_fa4_hd256_nonabsorb_varlen_dx.Proofs.FP.ReferenceGradientDot
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TrigonometricProfile
import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_thd_absorb_fwd.Proofs.FP.TraceSources
import bench.pretrain_kernels.tasks.local_mla_fa4_absorb_bi_linear_o_wgrad.Proofs.FP.InputFrame

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBackwardBridge

open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.PermutePair (Word)
open VeriTile.Triton.FP.NonAbsorbWideScore (fp)
open VeriTile.Triton.FP.FA4MLA (nan32)
open VeriTile.Triton.FP.StableTopKScratch (Trace)
open local_mla_fa4_te_rope_thd_absorb_fwd.TrigonometricProfile (backend primitive)
open local_mla_fa4_te_rope_thd_absorb_fwd.TraceSources (pin)
open local_mla_fa4_absorb_bi_linear_o_wgrad.InputFrame (avoids preserved)

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.finRange TileShape.allIndices

private abbrev body := Kernels.original.surfaceBody
private abbrev limits := WitnessInput.bounds
private abbrev slice (program : List ComputeStmt) (start count : Nat) := (program.drop start).take count

private def widthCode (rows : Nat) : ComputeKernel :=
  let vbmm_3 : RegionName := "vbmm_3"
  let vto_copy_24 : RegionName := "vto_copy_24"
  triton {
    r83_z = tl.arange($(rows))
    r83_value = tl.load($(vbmm_3) + ((((r83_z / $(16384)) % $(8)) * $(16384)) + (((r83_z / $(128)) % $(128)) * $(128)) + (r83_z % $(128))), dtype=tl.bfloat16)
    r83_value = r83_value.to(tl.float32)
    r83_value = tl.broadcast_to(r83_value, [$(rows)])
    tl.store($(vto_copy_24) + r83_z, r83_value)
  }

private theorem width_source : (widthCode 131072).surfaceBody = slice body 427 5 := rfl

private def evaluate (rest : Algebra Word) (rows : Nat) (s : State Word) :
    {t : State Word // run (backend rest) (widthCode rows).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [widthCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
    numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv,
    TileShape.axisDim, ofFloat, toFloat]
  try rfl

private theorem width_safe (rest : Algebra Word) (rows : Nat) (s : State Word) (b : RegionName → Nat)
    (readFit : 131072 ≤ b "vbmm_3") (outFit : rows ≤ b "vto_copy_24") :
    Safety.traceSafeList (backend rest) b (widthCode rows).surfaceBody s := by
  simp [widthCode, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg,
    numeric, bop, store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    TileShape.dropInsertedIndex, Option.bind, State.scatter_regs, integralMod, integralFloorDiv, TileShape.axisDim,
    ofFloat, toFloat, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp.eq_def,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive]
  repeat' constructor
  all_goals
    intro i
    first | exact i.isLt.trans_le outFit | exact Nat.lt_of_lt_of_le (by omega) readFit

attribute [local irreducible] evaluate Kernels.original in
private theorem widen (rest : Algebra Word) (s : State Word) :
    ∃ t, Trace (backend rest) limits (slice body 427 5) s t := by
  let t := evaluate rest 131072 s
  exact ⟨t.val, pin ⟨t.property, width_safe rest 131072 s limits (by decide +kernel) (by decide +kernel)⟩ width_source⟩

private theorem partition :
    slice body 411 8 ++ (slice body 419 4 ++ (slice body 423 4 ++ slice body 427 5)) =
      slice body 411 21 := rfl

attribute [local irreducible] Kernels.original in
theorem execute (rest : Algebra Word) (s : State Word) (word : s.mem "vsoftmax" 0 = fp nan32) :
    ∃ t, Trace (backend rest) limits (slice body 411 21) s t ∧ t.mem "vsoftmax" 0 = fp nan32 := by
  let m := primitive rest
  obtain ⟨a, projected⟩ := ReferenceGradientProjection.execute m s
  obtain ⟨b, valueRun⟩ := ReferenceValueAdjoint.execute m a
  obtain ⟨c, scores⟩ := ReferenceGradientDot.execute m b
  obtain ⟨t, widened⟩ := widen rest c
  have steps := pin (projected.concat (valueRun.concat (scores.concat widened))) partition
  exact ⟨t, steps, (preserved (backend rest) "vsoftmax" 0 _ (by decide +kernel) _ _ steps.ran).trans word⟩

#axiomsClean execute
end
end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_dx.ReferenceBackwardBridge
