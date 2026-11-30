import bench.pretrain_kernels.tasks.local_mla_fa4_nonabsorb_sink_fwd.Proofs.FP.RegisterRenaming

namespace VeriTile.Triton.FP.Structural.RegisterRenaming

open VeriTile Triton FP.Structural

private theorem maximum (names : Renaming) {shape : TileShape}
    (dimension : Fin shape.length) (keepDims : Bool)
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.reduceMax dimension keepDims a) (.reduceMax dimension keepDims b) := by
  constructor
  · intro α _ M precision state
    simp only [evalOp, inside.evaluation]
  · intro α _ M precision limit state
    simp only [Safety.safeOp, inside.safety]

private theorem exponential (names : Renaming) {shape : TileShape}
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.exp a) (.exp b) := by
  constructor
  · intro α _ M precision state
    simp only [evalOp, inside.evaluation]
  · intro α _ M precision limit state
    simp only [Safety.safeOp, inside.safety]

private theorem logarithm (names : Renaming) {shape : TileShape}
    {a b : Op .real shape} (inside : OpCorrespondence names a b) :
    OpCorrespondence names (.log a) (.log b) := by
  constructor
  · intro α _ M precision state
    simp only [evalOp, inside.evaluation]
  · intro α _ M precision limit state
    simp only [Safety.safeOp, inside.safety]

open Lean Meta Elab Tactic

/-- The softmax slices also require correspondence for FP maximum and exponential. -/
private def reductionRule : Name → Name → Option Name
  | ``ProgramCorrespondence, ``List.cons => some ``ProgramCorrespondence.cons
  | ``StatementCorrespondence, ``ComputeStmt.assign => some ``assignment_between
  | ``OpCorrespondence, ``Op.reduceMax => some ``maximum
  | ``OpCorrespondence, ``Op.exp => some ``exponential
  | ``OpCorrespondence, ``Op.log => some ``logarithm
  | ``OpCorrespondence, ``Op.add => some ``addition
  | ``OpCorrespondence, ``Op.div => some ``division
  | ``OpCorrespondence, ``Op.sub => some ``subtraction
  | ``OpCorrespondence, ``Op.castFloat => some ``RegisterRenaming.cast
  | ``OpCorrespondence, ``Op.withPrecision => some ``precision_scope
  | _, _ => none

private partial def proveReductionCorrespondence (goal : MVarId) : TacticM Unit :=
  goal.withContext do
    let (predicate, args) := (← instantiateMVars (← goal.getType)).getAppFnArgs
    let offset := if predicate == ``OpCorrespondence then 3 else 1
    if predicate == ``Eq then
      goal.refl
    else
      let some term := args[offset]? | throwError "Expected a reduction correspondence"
      let expr ← whnf term
      let ctor := expr.getAppFn.constName
      let rule ←
        if ctor == ``ComputeStmt.assign then do
          let rhs := expr.getAppArgs[3]!
          if rhs.getAppFn.constName == ``ComputeExpr.compute then do
            let computed := rhs.getAppArgs.back!
            if computed.getAppFn.constName == ``ComputeOp.alg then
              let fields := computed.getAppArgs
              let thm ← mkConstWithFreshMVarLevels ``compute_assignment
              pure (some (mkAppN thm #[args[0]!, fields[fields.size - 2]!, expr.getAppArgs[1]!]))
            else
              pure none
          else
            some <$> mkConstWithFreshMVarLevels ``assignment_between
        else
          (reductionRule predicate ctor).mapM fun name => liftMetaM (mkConstWithFreshMVarLevels name)
      match rule with
      | some certificate =>
        for subgoal in ← goal.apply certificate do
          unless ← subgoal.isAssigned do
            proveReductionCorrespondence subgoal
      | none =>
        let saved ← getGoals
        setGoals [goal]
        evalTactic (← `(tactic| prove_register_correspondence))
        setGoals saved

elab "prove_reduction_correspondence" : tactic => do
  proveReductionCorrespondence (← getMainGoal)
  replaceMainGoal []

#axiomsClean maximum
#axiomsClean exponential
#axiomsClean logarithm

end VeriTile.Triton.FP.Structural.RegisterRenaming
