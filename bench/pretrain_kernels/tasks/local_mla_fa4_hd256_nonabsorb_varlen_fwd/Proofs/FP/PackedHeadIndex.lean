import bench.pretrain_kernels.tasks.local_mla_fa4_te_rope_absorb_fwd.Proofs.FP.ConcatIndex

namespace VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.PackedHeadIndex

open VeriTile Triton FP.Structural
open VeriTile.Bench.PretrainKernels.local_mla_fa4_te_rope_absorb_fwd.ConcatIndex

private theorem constant_safe {α : Type} [Inhabited α] (M : Algebra α)
    (s : State α) (limits : RegionName → Nat) (n : Nat) :
    Safety.safeOp M none limits s (.constNat n) := by
  rw [Safety.safeOp.eq_def]
  trivial

private theorem const_eval {α : Type} [Inhabited α] (M : Algebra α) (precision : Option ComputeDType)
    (s : State α) (n : Nat) :
    FP.Structural.evalOp M precision (.constNat n) s = some (fun _ => n) := by
  rw [evalOp_unfold]

private def rotaryLane : Offset := .modulo .lane 256

private def guard (rows : Nat) (index : RegName) : Op .bool [rows] :=
  .lt .nat .scalarR (rotaryLane.expression rows index) (.constNat 192)

private theorem guard_eval {α : Type} [Inhabited α] (M : Algebra α)
    (rows : Nat) (index : RegName) (s : State α)
    (indexReady : s.regs .nat [rows] index = some (fun i => i.1.val)) :
    FP.Structural.evalOp M none (guard rows index) s =
      some (fun i => decide (i.1.val % 256 < 192)) := by
  rw [guard, evalOp_unfold]
  change (do
    let v ← FP.Structural.evalOp M none (rotaryLane.expression rows index) s
    let n ← FP.Structural.evalOp M none (.constNat 192) s
    pure (bop (fun x y : Nat => decide (x < y)) .scalarR v n)) = _
  rw [offset_eval M none rows index s _ indexReady rotaryLane, const_eval]
  rfl

def choose (rows : Nat) (index : RegName) (a b : Region .bf16) (left right : Offset) :
    ComputeExpr .bf16 [rows] :=
  .alg (.where (guard rows index) (load rows index a left) (load rows index b right))

theorem choose_eval {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (index : RegName)
    (s : State α) (indexReady : s.regs .nat [rows] index = some (fun i => i.1.val))
    (a b : Region .bf16) (left right : Offset) :
    evalExpr M (choose rows index a b left right) s =
      some (fun i => if i.1.val % 256 < 192
        then (s.mem (Region.cast a) (left.atLane i.1.val)).read .bf16
        else (s.mem (Region.cast b) (right.atLane i.1.val)).read .bf16) := by
  rw [choose, evalExpr, evalOp_unfold]
  change (do
    let active ← FP.Structural.evalOp M none (guard rows index) s
    let first ← FP.Structural.evalOp M none (load rows index a left) s
    let second ← FP.Structural.evalOp M none (load rows index b right) s
    pure (fun i => if active i then first i else second i)) = _
  rw [guard_eval M rows index s indexReady, load_eval M none rows index s _ indexReady a left,
    load_eval M none rows index s _ indexReady b right]
  simp [decide_eq_true_eq]

theorem choose_safe {α : Type} [Inhabited α] (M : Algebra α) (rows : Nat) (index : RegName)
    (s : State α) (indexReady : s.regs .nat [rows] index = some (fun i => i.1.val))
    (a b : Region .bf16) (left right : Offset) (limits : RegionName → Nat)
    (leftFits : ∀ i : Fin rows, left.atLane i.val < limits (Region.cast a))
    (rightFits : ∀ i : Fin rows, right.atLane i.val < limits (Region.cast b)) :
    Safety.safeExpr M limits s (choose rows index a b left right) := by
  rw [choose, Safety.safeExpr, Safety.safeOp.eq_def]
  refine ⟨?_, load_safe M none rows index s _ indexReady a left limits (fun i => leftFits i.1),
    load_safe M none rows index s _ indexReady b right limits (fun i => rightFits i.1)⟩
  rw [guard, Safety.safeOp.eq_def]
  exact ⟨offset_safe M none rows index s limits rotaryLane, constant_safe M s limits 192⟩

#axiomsClean choose_eval
#axiomsClean choose_safe

end VeriTile.Bench.PretrainKernels.local_mla_fa4_hd256_nonabsorb_varlen_fwd.PackedHeadIndex
