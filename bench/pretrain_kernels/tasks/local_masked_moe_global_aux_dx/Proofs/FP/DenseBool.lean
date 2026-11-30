import bench.pretrain_kernels.tasks.local_masked_moe_global_aux_dx.Proofs.FP.SortRegisters
import bench.pretrain_kernels.tasks.local_triton_topk.Proofs.FP.PrefixBase
import bench.support.FP.DenseRoundtrip

namespace VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.DenseBool

open VeriTile Triton FP.Structural FP.DenseRoundtrip
open VeriTile.Triton.FP.StableTopKScratch (Trace Frames)
open SortExecution (reg reg_eq_iff)

noncomputable section
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] TileShape.allIndices

def prepared {α : Type} (n : Nat) (stem : String) (s : State α) : State α :=
  s.setReg (reg stem .rowIndex) .nat [n] (fun i => i.1.val)

def indices (n : Nat) (stem : String) : Op .nat [n] := .ref .nat [n] (reg stem .rowIndex)

def code (n : Nat) (stem : String) (expr : Op .bool [n]) (out : RegionName) : List ComputeStmt :=
  [.assign .nat [n] (reg stem .rowIndex) (.alg (.arange n)),
   .assign .bool [n] (reg stem .value) (.alg expr),
   .assign .bool [n] (reg stem .value) (.alg (.ref .bool [n] (reg stem .value))),
   .store .bool [n] (.region (Region.cast out) (indices n stem))
     (.alg (.ref .bool [n] (reg stem .value))) .none]

theorem execute {α : Type} [Inhabited α] (n : Nat) (stem : String)
    (expr : Op .bool [n]) (out : RegionName) (M : Algebra α) (bounds : RegionName → Nat)
    (s : State α) (flags : Values α .bool [n])
    (reads : evalOp M none expr (prepared n stem s) = some flags)
    (checked : Safety.safeOp M none bounds (prepared n stem s) expr)
    (space : n ≤ bounds out) :
    ∃ t, Trace M bounds (code n stem expr out) s t ∧ Frames [(out, n)] s t ∧
      ∀ off : Fin n, t.mem out off.val = Cell.mk .bool (flags (off, PUnit.unit)) := by
  let a := prepared n stem s
  let b := a.setReg (reg stem .value) .bool [n] flags
  let c := b.setReg (reg stem .value) .bool [n] flags
  let t := (TileShape.allIndices [n]).foldl (fun state i => state.write out i.1.val (Cell.mk .bool (flags i))) c
  have start : step M (.assign .nat [n] (reg stem .rowIndex) (.alg (.arange n))) s = some a := by
    simp [step, evalExpr, evalOp_unfold, a, prepared]
  have compute : step M (.assign .bool [n] (reg stem .value) (.alg expr)) a = some b := by
    have readsAt : evalOp M none expr a = some flags := reads
    simp only [step, evalExpr, readsAt, Option.bind, Option.pure_def, b]
    rfl
  have ready : evalOp M none (.ref .bool [n] (reg stem .value)) b = some flags := by
    simp [b, evalOp_unfold, State.setReg]
  have broadcast : step M (.assign .bool [n] (reg stem .value) (.alg (.ref .bool [n] (reg stem .value)))) b =
      some c := by
    simp only [step, evalExpr, ready, Option.bind, Option.pure_def, c]
    rfl
  have index : evalOp M none (indices n stem) c = some (fun i => i.1.val) := by
    simp [indices, c, b, a, prepared, evalOp_unfold, State.setReg, reg_eq_iff]
  have value : evalOp M none (.ref .bool [n] (reg stem .value)) c = some flags := by
    simp [c, evalOp_unfold, State.setReg]
  have storeResult : step M (.store .bool [n] (.region (Region.cast out) (indices n stem))
      (.alg (.ref .bool [n] (reg stem .value))) .none) c = some t := by
    simp [step, evalExpr, value, store, index, Region.cast, t, State.scatter_regs]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [code, run, start, compute, broadcast, storeResult]
  · have safeStore : Safety.stepSafe M bounds
        (.store .bool [n] (.region (Region.cast out) (indices n stem))
          (.alg (.ref .bool [n] (reg stem .value))) .none) c := by
      simp [Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def, Safety.safeAddress,
        Safety.safeMask, Safety.addressSafe, Safety.maskActive, index, indices, Region.cast,
        c, b, a, prepared, State.setReg, reg_eq_iff, evalOp_unfold]
      intro lane
      exact lane.isLt.trans_le space
    have startSafe : Safety.stepSafe M bounds
        (.assign .nat [n] (reg stem .rowIndex) (.alg (.arange n))) s := by
      simp [Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def]
    have computeSafe : Safety.stepSafe M bounds
        (.assign .bool [n] (reg stem .value) (.alg expr)) a := by
      simpa only [Safety.stepSafe, Safety.safeExpr, a] using checked
    have broadcastSafe : Safety.stepSafe M bounds
        (.assign .bool [n] (reg stem .value) (.alg (.ref .bool [n] (reg stem .value)))) b := by
      simp [Safety.stepSafe, Safety.safeExpr, Safety.safeOp.eq_def, b, State.setReg]
    unfold code
    exact Safety.traceSafeList_cons_of_step startSafe start
      (Safety.traceSafeList_cons_of_step computeSafe compute
        (Safety.traceSafeList_cons_of_step broadcastSafe broadcast
          (Safety.traceSafeList_cons_of_step safeStore storeResult
            (Safety.traceSafeList_nil M bounds t))))
  · intro r off outside
    exact dense_frame n out _ c r off (outside (out, n) (by simp))
  · intro off
    exact dense_read n out (fun i => Cell.mk .bool (flags i)) c off

#axiomsClean execute

end
end VeriTile.Bench.PretrainKernels.local_masked_moe_global_aux_dx.DenseBool
