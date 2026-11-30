import bench.bug_detection.tasks.rope_theta_mismatch.Proofs.FP.AngleOutput
import bench.bug_detection.tasks.rope__sq16.Proofs.FP.Safety

namespace VeriTile.Triton.FP.RotaryAngle
open VeriTile Triton FP.Structural
open VeriTile.Triton.FP.RotaryPair (Carrier matrix_bound)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1500

theorem safe (M : Algebra Carrier) (v : Variant) (rows sequence : Nat)
    (b : RegionName → Nat) (q : rows*128 ≤ b "q") (y : rows*128 ≤ b "out") (s : State Carrier) :
    Safety.traceSafeList M b (source v rows sequence).surfaceBody s := by
  have reading (r : Fin rows) (j : Fin 128) : r.val*128+j.val < b "q" :=
    Nat.lt_of_lt_of_le (matrix_bound r j) q
  have peer (r : Fin rows) (j : Fin 128) : r.val*128+(if j.val<64 then j.val+64 else j.val-64) < b "q" :=
    reading r ⟨(if j.val<64 then j.val+64 else j.val-64),(RotaryPair.rotation_peer_bound .reference j)⟩
  have writing (r : Fin rows) (j : Fin 128) : r.val*128+j.val < b "out" :=
    Nat.lt_of_lt_of_le (matrix_bound r j) y
  cases v <;> simp [source, RotaryPair.referenceBody, newThetaBody, narrowFrequencyBody, halfAngleBody, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr,
    Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask, Safety.addressSafe,
    Safety.maskActive, run, step, evalExpr, evalComputeOp, evalOp_unfold, State.setReg, numeric, bop,
    numericEq, numericLt, natLt, integralMod, integralFloorDiv, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, TileShape.dropInsertedIndex]
  all_goals simp only [Safety.safeOp.eq_def, true_and, and_true]
  all_goals exact ⟨reading,fun r j => peer r j,reading,writing⟩

#axiomsClean safe
end
end VeriTile.Triton.FP.RotaryAngle
