import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.PartialsNumerics
import bench.pretrain_kernels.tasks.local_fused_aux_loss.Proofs.FP.RoundingNumerics

namespace VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 14500
set_option maxHeartbeats 9000000
set_option pp.maxSteps 1600

theorem safe_append (M : Algebra Carrier) (b : RegionName → Nat) {before after : List ComputeStmt}
    {s t : State Carrier} (first : Safety.traceSafeList M b before s)
    (ran : run M before s = some t) (second : Safety.traceSafeList M b after t) :
    Safety.traceSafeList M b (before ++ after) s := by
  apply (Safety.traceSafeList_append M b before after s).mpr
  refine ⟨first, ?_⟩
  intro actual h
  have equal : t = actual := Option.some.inj (ran.symm.trans h)
  simpa only [← equal] using second

def candidateExecution (rest : Algebra Carrier) (q : Rat) (law : ScaleLaw q)
    (tail cols steps : Nat) (positive : 0 < steps) (b : RegionName → Nat)
    (bound : Bounds (tail+3) (cols+1) b) (s : State Carrier) (data : WitnessInputs (tail+3) (cols+1) s) :
    {t : State Carrier //
      run (model rest q) (Kernels.candidate (tail+3) (cols+1) steps (q : ℝ)).surfaceBody s = some t ∧
      Safety.traceSafeList (model rest q) b
        (Kernels.candidate (tail+3) (cols+1) steps (q : ℝ)).surfaceBody s ∧
      t.mem "out" 0 = Cell.mk .real (scaleWord q)} := by
  let M := model rest q
  let rows := tail+3
  let width := cols+1
  let first := partialExecution M rows width steps (q : ℝ) b bound s data.configuration
  have cfg : first.val.mem "configurationSmCount" 0 = Cell.mk .nat 1 := by
    rw [first.property.2.2, if_neg (by intro h; exact (by decide : "configurationSmCount" ≠ partRegion) h.1)]
    exact data.configuration
  let prepared := prepRounds M first.val
  have prepRun : run M (prepCode rows width steps (q : ℝ)) first.val = some prepared :=
    prep_run M rows width steps (q : ℝ) first.val cfg
  let acc := fun _ : TileIndex [32] => M.literal none .real 0
  let looped := roundsExecution M rows width steps 0 (q : ℝ) b bound prepared
    (prep_ready M first.val) acc (prep_acc M first.val)
  have launch := round_launch M rows width steps (q : ℝ) prepared
  have launched := launch.trans (congrArg (fun x => x.bind some) looped.property.1)
  have launchedSafe := round_launch_safe M rows width steps (q : ℝ) prepared b looped.property.2.1
  let accumulated := roundFold M rows 0 steps prepared.mem acc
  let ending := tailExecution M rows width steps (q : ℝ) looped.val looped.property.2.2.2.1
    accumulated looped.property.2.2.2.2
  have endedSafe := tail_safe M rows width steps (q : ℝ) looped.val b bound
    looped.property.2.2.2.1 accumulated looped.property.2.2.2.2
  refine ⟨ending.val, ?_, ?_, ?_⟩
  · have ranFirst := first.property.1
    have ranEnd := ending.property
    change run M (Kernels.candidate rows width steps (q : ℝ)).surfaceBody s = _
    rw [candidate_parts]
    simp only [List.append_assoc]
    rw [run_append, ranFirst, Option.bind_some, run_append, prepRun, Option.bind_some,
      run_append, launched, Option.bind_some]
    exact ranEnd
  · change Safety.traceSafeList M b (Kernels.candidate rows width steps (q : ℝ)).surfaceBody s
    rw [candidate_parts]
    simp only [List.append_assoc]
    exact safe_append M b first.property.2.1 first.property.1
      (safe_append M b (prep_safe M rows width steps (q : ℝ) first.val b bound) prepRun
        (safe_append M b launchedSafe launched endedSafe))
  · have even : prepared.mem "candidate_vaux_forward_partials" 0 = Cell.mk .real zero := by
      change first.val.mem partRegion 0 = _
      rw [first.property.2.2, if_pos ⟨rfl, by dsimp [rows]; omega⟩]
      exact partial_zero rest q tail width s data law
    have odd : prepared.mem "candidate_vaux_forward_partials" 1 = Cell.mk .real (scaleWord q) := by
      change first.val.mem partRegion 1 = _
      rw [first.property.2.2, if_pos ⟨rfl, by dsimp [rows]; omega⟩]
      exact partial_one rest q tail cols s data law
    have out := tail_cell M rows width steps (q : ℝ) looped.val looped.property.2.2.2.1
      accumulated looped.property.2.2.2.2
    exact out.trans (congrArg (Cell.mk .real)
      (final_word rest q law rows steps (by dsimp [rows]; omega) positive prepared.mem even odd))

#axiomsClean safe_append
#axiomsClean candidateExecution
end
end VeriTile.Bench.PretrainKernels.local_fused_aux_loss.SourceGraph
