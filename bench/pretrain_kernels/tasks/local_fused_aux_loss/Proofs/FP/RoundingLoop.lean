import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.Original
import VeriTile.Triton.Float.StructuralSafetyLoops

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1500

def roundsBody (rows cols steps : Nat) (q : ℝ) : List ComputeStmt :=
  match ((Kernels.candidate rows cols steps q).surfaceBody[7]? : Option ComputeStmt) with
  | some (ComputeStmt.forRangeDyn _ _ _ _ code) => code
  | _ => []

def roundOffsets (step : Nat) : Values Carrier .nat [32] := fun i => i.1.val + step * 32
def roundLanes : Values Carrier .nat [32] := fun i => i.1.val
def outputLane : Values Carrier .nat [1] := fun i => i.1.val

structure RoundsReady (s : State Carrier) : Prop where
  lane : s.regs .nat [32] "r1_lane" = some roundLanes
  grid : s.regs .nat [] "r1_grid" = some (fun _ => 2)
  output : s.regs .nat [1] "r1_z" = some outputLane

def roundLoaded (M : Algebra Carrier) (rows step : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [32] :=
  fun i => let off := roundOffsets step i
    M.fp32Load (if off < rows ∧ off ≤ 1 then
      (mem "candidate_vaux_forward_partials" off).read .real else M.literal (some .fp32) .real 0)

def roundPromoted (M : Algebra Carrier) (rows step : Nat) (mem : RegionName → Nat → Cell Carrier) :
    Values Carrier .real [32] :=
  fun i => M.cast (some .fp64) .real .real (roundLoaded M rows step mem i)

def roundAccum (M : Algebra Carrier) (rows step : Nat) (mem : RegionName → Nat → Cell Carrier)
    (a : Values Carrier .real [32]) : Values Carrier .real [32] :=
  fun i => M.binary (some .fp64) .real .add (a i) (roundPromoted M rows step mem i)

def roundState (M : Algebra Carrier) (rows step : Nat) (s : State Carrier)
    (a : Values Carrier .real [32]) : State Carrier :=
  let stepReg := s.setReg "r1_step" .nat [] (fun _ => step)
  let offsets := stepReg.setReg "r1_part" .nat [32] (roundOffsets step)
  let loaded := offsets.setReg "r1_value" .real [32] (roundLoaded M rows step s.mem)
  let widened := loaded.setReg "r1_value" .real [32] (roundPromoted M rows step s.mem)
  widened.setReg "r1_acc" .real [32] (roundAccum M rows step s.mem a)

theorem round_step (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (s : State Carrier) (ready : RoundsReady s) (a : Values Carrier .real [32])
    (ha : s.regs .real [32] "r1_acc" = some a) :
    run M (roundsBody rows cols steps q) (s.setReg "r1_step" .nat [] (fun _ => cur)) =
      some (roundState M rows cur s a) := by
  simp [roundsBody, Kernels.candidate, ComputeKernel.surfaceBody, roundState, roundAccum,
    roundPromoted, roundLoaded, roundOffsets, roundLanes,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, numeric, natLt, bop, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    State.setReg_ne_name, ready.lane, ready.grid, ha, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem round_safe (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier) (ready : RoundsReady s)
    (a : Values Carrier .real [32]) (ha : s.regs .real [32] "r1_acc" = some a) :
    Safety.traceSafeList M b (roundsBody rows cols steps q) (s.setReg "r1_step" .nat [] (fun _ => cur)) := by
  simp [roundsBody, Kernels.candidate, ComputeKernel.surfaceBody, RoundsReady,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    run, step, evalExpr, evalComputeOp, evalOp_unfold, numeric, natLt, bop, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex, Option.bind,
    State.setReg_ne_name, ready.lane, ready.grid, ha, roundLanes, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Safety.safeOp.eq_def, and_true]
  intro i h _
  exact Nat.lt_of_lt_of_le h bound.partials

theorem roundState_ready (M : Algebra Carrier) (rows cur : Nat) (s : State Carrier)
    (a : Values Carrier .real [32]) (ready : RoundsReady s) : RoundsReady (roundState M rows cur s a) := by
  constructor <;> simp [roundState, State.setReg_ne_name, ready.lane, ready.grid, ready.output]

def roundFold (M : Algebra Carrier) (rows cur stop : Nat) (mem : RegionName → Nat → Cell Carrier)
    (a : Values Carrier .real [32]) : Values Carrier .real [32] :=
  if cur < stop then roundFold M rows (cur+1) stop mem (roundAccum M rows cur mem a) else a
termination_by stop-cur
decreasing_by omega

def roundsExecution (M : Algebra Carrier) (rows cols steps cur : Nat) (q : ℝ)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (s : State Carrier) (ready : RoundsReady s)
    (a : Values Carrier .real [32]) (ha : s.regs .real [32] "r1_acc" = some a) :
    {t : State Carrier //
      range M "r1_step" cur steps 1 (roundsBody rows cols steps q) s = some t ∧
      Safety.rangeSafe M b "r1_step" cur steps 1 (roundsBody rows cols steps q) s ∧
      t.mem = s.mem ∧ RoundsReady t ∧
      t.regs .real [32] "r1_acc" = some (roundFold M rows cur steps s.mem a)} := by
  by_cases inside : cur < steps
  · let next := roundState M rows cur s a
    have runNext := round_step M rows cols steps cur q s ready a ha
    have safeNext := round_safe M rows cols steps cur q b bound s ready a ha
    have memNext : next.mem = s.mem := rfl
    have valNext : next.regs .real [32] "r1_acc" = some (roundAccum M rows cur s.mem a) := by
      simp [next, roundState]
    let tail := roundsExecution M rows cols steps (cur+1) q b bound next
      (roundState_ready M rows cur s a ready) (roundAccum M rows cur s.mem a) valNext
    refine ⟨tail.val, ?_, ?_, tail.property.2.2.1.trans memNext, tail.property.2.2.2.1, ?_⟩
    · rw [range.eq_1]
      simp only [show (1 : Nat) ≠ 0 by decide, inside, ↓reduceIte, runNext, Option.bind_some]
      exact tail.property.1
    · rw [Safety.rangeSafe.eq_1]
      simp only [show (1 : Nat) ≠ 0 by decide, inside, ↓reduceIte, runNext]
      exact ⟨safeNext, tail.property.2.1⟩
    · have nextFold : roundFold M rows cur steps s.mem a =
          roundFold M rows (cur+1) steps next.mem (roundAccum M rows cur s.mem a) := by
        rw [roundFold.eq_1, if_pos inside]
        rfl
      exact tail.property.2.2.2.2.trans (congrArg some nextFold.symm)
  · refine ⟨s, ?_, ?_, rfl, ready, ?_⟩
    · rw [range.eq_1]
      simp [inside]
    · rw [Safety.rangeSafe.eq_1]
      simp [inside]
    · rw [roundFold.eq_1]
      simpa only [inside, ↓reduceIte] using ha
termination_by steps-cur
decreasing_by omega

#axiomsClean round_step
#axiomsClean round_safe
#axiomsClean roundState_ready
#axiomsClean roundsExecution
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
