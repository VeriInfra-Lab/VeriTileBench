import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.RoundingLoop

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 1500

def prepRounds (M : Algebra Carrier) (s : State Carrier) : State Carrier :=
  let output := s.setReg "r1_z" .nat [1] outputLane
  let lanes := output.setReg "r1_lane" .nat [32] roundLanes
  let accum := lanes.setReg "r1_acc" .real [32] (fun _ => M.literal none .real 0)
  accum.setReg "r1_grid" .nat [] (fun _ => 2)

theorem prep_ready (M : Algebra Carrier) (s : State Carrier) : RoundsReady (prepRounds M s) := by
  constructor <;> simp [prepRounds, State.setReg_ne_name]

theorem prep_acc (M : Algebra Carrier) (s : State Carrier) :
    (prepRounds M s).regs .real [32] "r1_acc" = some (fun _ => M.literal none .real 0) := by
  simp [prepRounds, State.setReg_ne_name]

def prepCode (rows cols steps : Nat) (q : ℝ) :=
  ((Kernels.candidate rows cols steps q).surfaceBody.drop 3).take 4

theorem prep_run (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ)
    (s : State Carrier) (cfg : s.mem "configurationSmCount" 0 = Cell.mk .nat 1) :
    run M (prepCode rows cols steps q) s = some (prepRounds M s) := by
  have outLaneEq : outputLane = (fun _ => 0) := by
    funext i
    exact Fin.val_eq_zero i.1
  simp [prepCode, prepRounds, Kernels.candidate, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, cfg, roundLanes, outLaneEq,
    show (0.0 : ℝ) = 0 by norm_num]
  rfl

theorem prep_safe (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ) (s : State Carrier)
    (b : RegionName → Nat) (bound : Bounds rows cols b) :
    Safety.traceSafeList M b (prepCode rows cols steps q) s := by
  simp [prepCode, Kernels.candidate, ComputeKernel.surfaceBody,
    Safety.traceSafeList, Safety.stepSafe, Safety.safeExpr, Safety.safeCompute, Safety.safeOp,
    Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind]
  exact bound.configuration

def postCode (rows cols steps : Nat) (q : ℝ) :=
  (Kernels.candidate rows cols steps q).surfaceBody.drop 8

def finalAcc (M : Algebra Carrier) (a : Values Carrier .real [32]) : Carrier :=
  M.cast (some .fp32) .real .real
    (M.cast (some .fp32) .real .real (M.reduceSum none (shape := [32]) 0 Bool.false a PUnit.unit))

def candidateScalar (M : Algebra Carrier) (a : Values Carrier .real [32]) : Carrier :=
  M.fp32Load (finalAcc M a)

def tailExecution (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ)
    (s : State Carrier) (ready : RoundsReady s) (a : Values Carrier .real [32])
    (ha : s.regs .real [32] "r1_acc" = some a) :
    {t : State Carrier // run M (postCode rows cols steps q) s = some t} := by
  refine ⟨?_,?_⟩
  swap
  simp [postCode, Kernels.candidate, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, ready.output, outputLane,
    State.setReg_ne_name, State.scatter_regs, ha, store]
  rfl

theorem tail_cell (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ)
    (s : State Carrier) (ready : RoundsReady s) (a : Values Carrier .real [32])
    (ha : s.regs .real [32] "r1_acc" = some a) :
    (tailExecution M rows cols steps q s ready a ha).val.mem "out" 0 =
      Cell.mk .real (candidateScalar M a) := by
  have indices : TileShape.allIndices [1] = [((0 : Fin 1), PUnit.unit)] := rfl
  simp only [tailExecution, indices, List.foldl_cons, List.foldl_nil, State.write_same,
    Cell.read_same, candidateScalar, finalAcc, ofFloat, toFloat, id_eq]
  rfl

theorem tail_safe (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ) (s : State Carrier)
    (b : RegionName → Nat) (bound : Bounds rows cols b) (ready : RoundsReady s)
    (a : Values Carrier .real [32]) (ha : s.regs .real [32] "r1_acc" = some a) :
    Safety.traceSafeList M b (postCode rows cols steps q) s := by
  simp [postCode, Kernels.candidate, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, numeric, bop, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex,
    Broadcast.rightIndex, Option.bind, ready.output, outputLane, State.setReg_ne_name, State.scatter_regs,
    ha, store]
  simp only [Safety.safeOp.eq_def, and_true, true_and]
  exact ⟨bound.forward, bound.out⟩

theorem candidate_parts (rows cols steps : Nat) (q : ℝ) :
    (Kernels.candidate rows cols steps q).surfaceBody =
      (Kernels.candidate rows cols steps q).surfaceBody.take 3 ++ prepCode rows cols steps q ++
      [ComputeStmt.forRangeDyn "r1_step" (.constNat 0) (.constNat steps) (.constNat 1) (roundsBody rows cols steps q)] ++
      postCode rows cols steps q := by
  rfl

theorem round_launch (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ) (s : State Carrier) :
    run M [ComputeStmt.forRangeDyn "r1_step" (.constNat 0) (.constNat steps) (.constNat 1)
      (roundsBody rows cols steps q)] s =
      (range M "r1_step" 0 steps 1 (roundsBody rows cols steps q) s).bind some := by
  simp [run, step, evalOp_unfold, Option.bind]

theorem round_launch_safe (M : Algebra Carrier) (rows cols steps : Nat) (q : ℝ) (s : State Carrier)
    (b : RegionName → Nat)
    (hs : Safety.rangeSafe M b "r1_step" 0 steps 1 (roundsBody rows cols steps q) s) :
    Safety.traceSafeList M b [ComputeStmt.forRangeDyn "r1_step" (.constNat 0) (.constNat steps)
      (.constNat 1) (roundsBody rows cols steps q)] s := by
  simp [Safety.traceSafeList, Safety.stepSafe, Safety.safeOp, step, evalOp_unfold, Option.bind]
  exact ⟨hs, by split <;> trivial⟩

#axiomsClean prep_ready
#axiomsClean prep_acc
#axiomsClean prep_run
#axiomsClean prep_safe
#axiomsClean tailExecution
#axiomsClean tail_cell
#axiomsClean tail_safe
#axiomsClean candidate_parts
#axiomsClean round_launch
#axiomsClean round_launch_safe
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
