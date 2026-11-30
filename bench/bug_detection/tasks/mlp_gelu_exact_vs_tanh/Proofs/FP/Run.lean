import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Compute
import bench.bug_detection.tasks.mlp_gelu_exact_vs_tanh.Proofs.FP.Values

namespace VeriTile.Triton.FP.GeluComparison
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_mask_add_vs_fill.SourceGraph
open VeriTile.Triton.FP.OnlineSoftmax (dot16)
open VeriTile.Triton.FP.MoETopKRenorm (matrixScatter)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 7800000
set_option linter.unusedSimpArgs false

def dotState (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) : State Carrier :=
  firstDots M dot (loadState (axisState s))

def projectedGate (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) :
    Values Carrier .bf16 [16,1024] :=
  projected M dot (inputTile s.mem) (firstWeight s.mem "gate")

def projectedUp (M : Algebra Carrier) (dot : Generic.DotOracle) (s : State Carrier) :
    Values Carrier .bf16 [16,1024] :=
  projected M dot (inputTile s.mem) (firstWeight s.mem "up")

def gateState (M : Algebra Carrier) (dot : Generic.DotOracle) (candidate : Bool) (s : State Carrier) : State Carrier :=
  actState M candidate (dotState M dot s) (projectedGate M dot s) (projectedUp M dot s)

def downState (M : Algebra Carrier) (dot : Generic.DotOracle) (candidate : Bool) (s : State Carrier) : State Carrier :=
  loadDown (gateState M dot candidate s)

def finalState (M : Algebra Carrier) (dot : Generic.DotOracle) (candidate : Bool) (s : State Carrier) : State Carrier :=
  let g := gated M candidate (projectedGate M dot s) (projectedUp M dot s)
  outState M dot (downState M dot candidate s) g (downWeight s.mem)

theorem gate_regs (M : Algebra Carrier) (dot : Generic.DotOracle) (candidate : Bool) (s : State Carrier) :
    Axes (gateState M dot candidate s) := by
  constructor <;> simp [gateState,dotState,actState,firstDots,loadState,axisState,State.setReg]

theorem down_regs (M : Algebra Carrier) (dot : Generic.DotOracle) (candidate : Bool) (s : State Carrier) :
    Axes (downState M dot candidate s) := by
  let actual := gate_regs M dot candidate s
  constructor <;> simp [downState,loadDown,State.setReg,actual.row,actual.hidden,actual.col]

attribute [local irreducible] matrixScatter outState in
theorem trace (M : Algebra Carrier) (dot : Generic.DotOracle) (ok : Generic.DotSupport M dot) (candidate : Bool)
    (b : RegionName → Nat) (valid : Bounds b) (s : State Carrier) :
    run M (program candidate) s=some (finalState M dot candidate s) ∧
      Safety.traceSafeList M b (program candidate) s := by
  let axes := axisState s
  let loadedState := loadState axes
  let dots := dotState M dot s
  let gate := gateState M dot candidate s
  let down := downState M dot candidate s
  have knownAxes := setup_regs s
  have loading := load_run M axes knownAxes
  have projecting := dot_run M dot ok loadedState (loaded axes knownAxes)
  have g : dots.regs .bf16 [16,1024] "g"=some (projectedGate M dot s) := rfl
  have u : dots.regs .bf16 [16,1024] "u"=some (projectedUp M dot s) := rfl
  have applyGate := gate_run M candidate dots _ _ g u
  have loadLast := down_run M gate (gate_regs M dot candidate s)
  have d : down.regs .bf16 [1024,2048] "wd"=some (downWeight s.mem) := rfl
  have a : down.regs .bf16 [16,1024] "a"=
      some (gated M candidate (projectedGate M dot s) (projectedUp M dot s)) := rfl
  have stores := out_run M dot ok down (down_regs M dot candidate s) _ _ a d
  have bounded := out_safe M dot ok b valid down (down_regs M dot candidate s) _ _ a d
  rw [source_code]
  refine ⟨?_,?_⟩
  · exact append_run (setup_run M s) (append_run loading (append_run projecting
      (append_run applyGate (append_run loadLast stores))))
  · exact append_safe (setup_run M s) (setup_safe M b s)
      (append_safe loading (input_safe M b valid axes knownAxes)
        (append_safe projecting (dot_safe M b loadedState)
          (append_safe applyGate (gate_safe M candidate b dots)
            (append_safe loadLast (down_safe M b valid gate (gate_regs M dot candidate s)) bounded))))

private theorem outState_first (M : Algebra Carrier) (dot : Generic.DotOracle)
    (s : State Carrier) (a : Values Carrier .bf16 [16,1024]) (d : Values Carrier .bf16 [1024,2048]) :
    (outState M dot s a d).mem "out" 0 =
      Cell.mk .bf16 (projected M dot a d (0, 0, PUnit.unit)) := rfl

attribute [local irreducible] outState dot16 in
private theorem finalState_first (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier) :
    (finalState (profile rest) (dot16 rest) candidate s).mem "out" 0 =
      Cell.mk .bf16 (outTile rest candidate s.mem (0, 0, PUnit.unit)) := by
  unfold finalState outTile gatedTile projectedGate projectedUp
  exact outState_first (profile rest) (dot16 rest) (downState (profile rest) (dot16 rest) candidate s)
    (gated (profile rest) candidate (gTile rest s.mem) (uTile rest s.mem)) (downWeight s.mem)

theorem observed (rest : Algebra Carrier) (candidate : Bool) (s : State Carrier) (sample : Sample s.mem) :
    (finalState (profile rest) (dot16 rest) candidate s).mem "out" 0=
      Cell.mk .bf16 (value16 (expected candidate)) :=
  (finalState_first rest candidate s).trans
    (congrArg (Cell.mk .bf16) (output_word rest candidate s.mem sample))

#axiomsClean trace
#axiomsClean observed
end
end VeriTile.Triton.FP.GeluComparison
