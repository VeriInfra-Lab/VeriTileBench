import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Triton.Float.ScalarOps
import VeriTile.Triton.Float.Structural
import VeriTile.Meta.StatementAudit
import bench.support.FP.PointwiseScratch
import VeriTile.Meta.Disprove
import Mathlib.Tactic.FinCases


namespace VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph.Observation
open VeriTile Triton FP.Structural
noncomputable section

abbrev Cells {α : Type} (io : ProgramIO α α) :=
  (o : Fin io.outputs.length) → TileIndex io.outputs[o].shape → Option (Cell α)

def observe {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p : ProgramIO.GuardedProgram io allowed domain) (vals : io.Inputs) (initial : State α) :
    Option (Cells io) := by
  classical
  exact (runSchedule p.jobs initial).map fun final o j =>
    if io.outputMask o vals j then some (mapCell id (final.mem io.outputs[o].buf (io.write o vals j))) else none

theorem of_equivalent {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain)
    (equivalent : ProgramIO.GuardedProgram.Equivalent p q)
    (vals : io.Inputs) (permitted : allowed vals) (bounds : RegionName → Nat)
    (bounded : io.InBounds bounds vals) (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  obtain ⟨_,_,left,right,hl,hr,outputs,_,_⟩ := equivalent vals permitted bounds bounded initial inputs
  have hleft : runSchedule p.jobs initial = some left := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hl
  have hright : runSchedule q.jobs initial = some right := by
    simpa [ProgramIO.GuardedProgram.implementation,ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant,ProgramIO.Implementation.relativeVariant,ProgramIO.Variant.toProgramIO] using hr
  simp only [observe,hleft,hright,Option.map_some]
  congr 1
  funext o j
  by_cases active : io.outputMask o vals j
  · simp only [if_pos active]
    exact congrArg some (outputs o j active)
  · simp only [if_neg active]

open scoped VeriTile.Spec
/-- Every complete guarded program derivation preserves its actual observed
partial execution. A syntax edge has equal complete implementation context;
structural/numerical edges carry the full independently checked IO judgment. -/
theorem of_equiv {α : Type} [Inhabited α] {io : ProgramIO α α}
    {allowed : io.Inputs → Prop} {domain : FP.Guarded.Domain α}
    (p q : ProgramIO.GuardedProgram io allowed domain) (R : Spec.Assumptions FP.GuardedFragment)
    (equivalent : p ≡[R] q) (vals : io.Inputs) (permitted : allowed vals)
    (bounds : RegionName → Nat) (bounded : io.InBounds bounds vals)
    (initial : State α) (inputs : io.InputCells vals initial) :
    observe p vals initial = observe q vals initial := by
  have derivation := equivalent.derivation
  change Spec.ProgramDerivation (fun p q => ProgramIO.GuardedProgram.Equivalent p q) R p q at derivation
  clear equivalent
  induction derivation with
  | refl p => rfl
  | «syntax» signature context proof =>
    change _ = _ at context
    subst_vars
    rfl
  | structural signature proof => exact of_equivalent _ _ proof vals permitted bounds bounded initial inputs
  | numerical signature proof => exact of_equivalent _ _ proof.2.2 vals permitted bounds bounded initial inputs
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second

#axiomsClean of_equivalent
#axiomsClean of_equiv
end
end VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph.Observation
namespace VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph
open VeriTile Triton
noncomputable section
/-- Int-to-FP32 nearest-even conversion followed by BF16 nearest-even storage.
The common carrier represents BF16 storage by its exact widening to FP32.
Only the two primitives used by this Boolean/integer program are supplied;
unused numerical operations retain the explicit parameter. -/
def model (rest : FP.Structural.Algebra (FP.Value .fp32)) : FP.Structural.Algebra (FP.Value .fp32) :=
  { rest with
    fromInt := fun _ z => FP.round .fp32 .ieeeValue (z : Rat)
    cast := fun p src dst value =>
      if src = .real ∧ dst = .bf16 then
        FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue value)
      else rest.cast p src dst value }

theorem converted_zero (rest : FP.Structural.Algebra (FP.Value .fp32)) :
    (model rest).cast none .real .bf16 ((model rest).fromInt none 0) = FP.Value.zero .fp32 := by
  change FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (FP.round .fp32 .ieeeValue (0 : Rat))) = _
  decide +kernel

set_option maxRecDepth 10000 in
theorem converted_one (rest : FP.Structural.Algebra (FP.Value .fp32)) :
    (model rest).cast none .real .bf16 ((model rest).fromInt none 1) = FP.Value.ofBits .fp32 0x3f800000 := by
  simp only [model, and_self, if_true, Int.cast_one]
  decide +kernel

theorem converted_distinct (rest : FP.Structural.Algebra (FP.Value .fp32)) :
    (model rest).cast none .real .bf16 ((model rest).fromInt none 0) ≠
    (model rest).cast none .real .bf16 ((model rest).fromInt none 1) := by
  rw [converted_zero,converted_one]
  decide +kernel
#axiomsClean converted_zero
#axiomsClean converted_one
#axiomsClean converted_distinct
end
end VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph
namespace VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem range_total {α : Type} [Inhabited α] (M : Algebra α)
    (idx : RegName) (body : List ComputeStmt) (limit : Nat)
    (invariant : Nat → State α → Prop)
    (advance : ∀ lane, lane < limit → ∀ state, invariant lane state →
      ∃ next, run M body (state.setReg idx .nat [] (fun _ => lane)) = some next ∧ invariant (lane+1) next)
    (start : Nat) (bounded : start ≤ limit) (state : State α) (valid : invariant start state) :
    ∃ final, range M idx start limit 1 body state = some final ∧ invariant limit final := by
  rw [range.eq_1]
  by_cases active : start < limit
  · obtain ⟨next, ran, ready⟩ := advance start active state valid
    obtain ⟨final, finished, invariantAtLimit⟩ :=
      range_total M idx body limit invariant advance (start + 1) (by omega) next ready
    exact ⟨final, by simp [active, ran, finished], invariantAtLimit⟩
  · obtain rfl : start = limit := by omega
    exact ⟨state, by simp, valid⟩
termination_by limit-start
decreasing_by omega

def originalSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vneg_ptr : RegionName := "vneg"
  let vremainder_ptr : RegionName := "vremainder"
  let veq_ptr : RegionName := "veq"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vcumsum_ptr : RegionName := "vcumsum"
  let vle_ptr : RegionName := "vle"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  let vwhere_ptr : RegionName := "vwhere"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r0_z = tl.arange($(2048))
    r0_value = tl.where(tl.load($(input0_ptr) + (((r0_z % $(128)) * $(16)) + ((r0_z / $(128)) % $(16))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(2048)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(16))
    r1_value = tl.full([$(16)], $(0), dtype=tl.int64)
    for r1_lane in range($(128)) {
      r1_value = r1_value + tl.load($(vto_copy_ptr) + ((r1_z * $(128)) + r1_lane), dtype=tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(16)])
    tl.store($(vsum_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(16))
    r2_value = -tl.load($(vsum_1_ptr) + r2_z, dtype=tl.int64)
    r2_value = tl.broadcast_to(r2_value, [$(16)])
    tl.store($(vneg_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(16))
    r3_value = (tl.load($(vneg_ptr) + r3_z, dtype=tl.int64) % tl.full([], $(16), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(16)])
    tl.store($(vremainder_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(2048))
    r4_value = (tl.load($(vto_copy_ptr) + ((((r4_z / $(128)) % $(16)) * $(128)) + (r4_z % $(128))), dtype=tl.int64) == tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(2048)])
    tl.store($(veq_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(2048))
    r5_value = tl.where(tl.load($(veq_ptr) + ((((r5_z / $(128)) % $(16)) * $(128)) + (r5_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(2048)])
    tl.store($(vto_copy_1_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(2048))
    r6_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(2048)])
    for r6_lane in range($(128)) {
      r6_value = tl.where(r6_lane <= (r6_z % $(128)), (r6_value + tl.load($(vto_copy_1_ptr) + ((((r6_z / $(128)) % $(16)) * $(128)) + (r6_lane % $(128))), dtype=tl.int64)), r6_value)
    }
    r6_value = tl.broadcast_to(r6_value, [$(2048)])
    tl.store($(vcumsum_ptr) + r6_z, r6_value)
    r7_z = tl.arange($(2048))
    r7_value = (tl.load($(vcumsum_ptr) + ((((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.int64) <= tl.load($(vremainder_ptr) + ((r7_z / $(128)) % $(16)), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(2048)])
    tl.store($(vle_ptr) + r7_z, r7_value)
    r8_z = tl.arange($(2048))
    r8_value = (tl.load($(veq_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.int1) & tl.load($(vle_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.int1))
    r8_value = tl.broadcast_to(r8_value, [$(2048)])
    tl.store($(vbitwise_and_ptr) + r8_z, r8_value)
    r9_z = tl.arange($(2048))
    r9_value = tl.where(tl.load($(vbitwise_and_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.load($(vto_copy_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(2048)])
    tl.store($(vwhere_ptr) + r9_z, r9_value)
    r10_z = tl.arange($(2048))
    r10_value = tl.toReal(tl.load($(vwhere_ptr) + (((r10_z % $(16)) * $(128)) + ((r10_z / $(16)) % $(128))), dtype=tl.int64))
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(2048)])
    tl.store($(vto_copy_2_ptr) + r10_z, r10_value)
    z = tl.arange($(2048))
    value = tl.load($(vto_copy_2_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where(tl.load($(input0_ptr) + (((r0_z % $(128)) * $(16)) + ((r0_z / $(128)) % $(16))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

def original0Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original0, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsum_1_ptr : RegionName := "vsum_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r1_lane in range($(128)) {
      r1_value = r1_value + tl.load($(vto_copy_ptr) + ((r1_z * $(128)) + r1_lane), dtype=tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vsum_1_ptr) + r1_z, r1_value)
  }

def original2 (n : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := "vsum_1"
  let vneg_ptr : RegionName := "vneg"
  triton {
    r2_z = tl.arange($(n))
    r2_value = -tl.load($(vsum_1_ptr) + r2_z, dtype=tl.int64)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vneg_ptr) + r2_z, r2_value)
  }

def original2Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original2 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original2, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let vneg_ptr : RegionName := "vneg"
  let vremainder_ptr : RegionName := "vremainder"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(vneg_ptr) + r3_z, dtype=tl.int64) % tl.full([], $(16), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vremainder_ptr) + r3_z, r3_value)
  }

def original3Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original3, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let veq_ptr : RegionName := "veq"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(vto_copy_ptr) + ((((r4_z / $(128)) % $(16)) * $(128)) + (r4_z % $(128))), dtype=tl.int64) == tl.full([], $(0), dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(veq_ptr) + r4_z, r4_value)
  }

def original4Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original4 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original4, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where(tl.load($(veq_ptr) + ((((r5_z / $(128)) % $(16)) * $(128)) + (r5_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vto_copy_1_ptr) + r5_z, r5_value)
  }

def original5Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original5 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original5, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original5Execution

def original6 (n : Nat) : ComputeKernel :=
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vcumsum_ptr : RegionName := "vcumsum"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(n)])
    for r6_lane in range($(128)) {
      r6_value = tl.where(r6_lane <= (r6_z % $(128)), (r6_value + tl.load($(vto_copy_1_ptr) + ((((r6_z / $(128)) % $(16)) * $(128)) + (r6_lane % $(128))), dtype=tl.int64)), r6_value)
    }
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vcumsum_ptr) + r6_z, r6_value)
  }

def original7 (n : Nat) : ComputeKernel :=
  let vremainder_ptr : RegionName := "vremainder"
  let vcumsum_ptr : RegionName := "vcumsum"
  let vle_ptr : RegionName := "vle"
  triton {
    r7_z = tl.arange($(n))
    r7_value = (tl.load($(vcumsum_ptr) + ((((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.int64) <= tl.load($(vremainder_ptr) + ((r7_z / $(128)) % $(16)), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vle_ptr) + r7_z, r7_value)
  }

def original7Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original7 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original7, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original7Execution

def original8 (n : Nat) : ComputeKernel :=
  let veq_ptr : RegionName := "veq"
  let vle_ptr : RegionName := "vle"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  triton {
    r8_z = tl.arange($(n))
    r8_value = (tl.load($(veq_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.int1) & tl.load($(vle_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.int1))
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vbitwise_and_ptr) + r8_z, r8_value)
  }

def original8Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original8 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original8, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original8Execution

def original9 (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  let vwhere_ptr : RegionName := "vwhere"
  triton {
    r9_z = tl.arange($(n))
    r9_value = tl.where(tl.load($(vbitwise_and_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.load($(vto_copy_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vwhere_ptr) + r9_z, r9_value)
  }

def original9Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original9 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original9, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original9Execution

def original10 (n : Nat) : ComputeKernel :=
  let vwhere_ptr : RegionName := "vwhere"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    r10_z = tl.arange($(n))
    r10_value = tl.toReal(tl.load($(vwhere_ptr) + (((r10_z % $(16)) * $(128)) + ((r10_z / $(16)) % $(128))), dtype=tl.int64))
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r10_z, r10_value)
  }

def original10Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original10 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original10, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original10Execution

def original11 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_2_ptr : RegionName := "vto_copy_2"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vto_copy_2_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original11Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original11 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original11, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean original11Execution

theorem original_stages : (originalSource).surfaceBody =
  (original0 2048).surfaceBody ++ ((original1 16).surfaceBody ++ ((original2 16).surfaceBody ++ ((original3 16).surfaceBody ++ ((original4 2048).surfaceBody ++ ((original5 2048).surfaceBody ++ ((original6 2048).surfaceBody ++ ((original7 2048).surfaceBody ++ ((original8 2048).surfaceBody ++ ((original9 2048).surfaceBody ++ ((original10 2048).surfaceBody ++ ((original11 2048).surfaceBody))))))))))) := by rfl

def candidateSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vsum_1_ptr : RegionName := "vsum_1"
  let vremainder_ptr : RegionName := "vremainder"
  let veq_ptr : RegionName := "veq"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vcumsum_ptr : RegionName := "vcumsum"
  let vle_ptr : RegionName := "vle"
  let vbitwise_and_ptr : RegionName := "vbitwise_and"
  let vwhere_ptr : RegionName := "vwhere"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vne_ptr : RegionName := "candidate_vne"
  let candidate_vrsub_ptr : RegionName := "candidate_vrsub"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vle_ptr : RegionName := "candidate_vle"
  let candidate_vbitwise_and_ptr : RegionName := "candidate_vbitwise_and"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r0_z = tl.arange($(2048))
    r0_value = tl.where(tl.load($(input0_ptr) + (((r0_z % $(128)) * $(16)) + ((r0_z / $(128)) % $(16))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(2048)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(16))
    r1_value = tl.full([$(16)], $(0), dtype=tl.int64)
    for r1_lane in range($(128)) {
      r1_value = r1_value + tl.load($(candidate_vto_copy_ptr) + ((r1_z * $(128)) + r1_lane), dtype=tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(16)])
    tl.store($(candidate_vsum_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(16))
    r2_value = (tl.load($(candidate_vsum_1_ptr) + r2_z, dtype=tl.int64) % tl.full([], $(16), dtype=tl.int64))
    r2_value = tl.broadcast_to(r2_value, [$(16)])
    tl.store($(candidate_vremainder_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(16))
    r3_value = (tl.load($(candidate_vremainder_ptr) + r3_z, dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(16)])
    tl.store($(candidate_vne_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(16))
    r4_value = (tl.full([], $(16), dtype=tl.int64) - tl.load($(candidate_vremainder_ptr) + r4_z, dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(16)])
    tl.store($(candidate_vrsub_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(16))
    r5_value = tl.where(tl.load($(candidate_vne_ptr) + r5_z, dtype=tl.int1), tl.load($(candidate_vrsub_ptr) + r5_z, dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(16)])
    tl.store($(candidate_vwhere_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(2048))
    r6_value = (tl.load($(candidate_vto_copy_ptr) + ((((r6_z / $(128)) % $(16)) * $(128)) + (r6_z % $(128))), dtype=tl.int64) == tl.full([], $(0), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(2048)])
    tl.store($(candidate_veq_ptr) + r6_z, r6_value)
    r7_z = tl.arange($(2048))
    r7_value = tl.where(tl.load($(candidate_veq_ptr) + ((((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(2048)])
    tl.store($(candidate_vto_copy_1_ptr) + r7_z, r7_value)
    r8_z = tl.arange($(2048))
    r8_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(2048)])
    for r8_lane in range($(128)) {
      r8_value = tl.where(r8_lane <= (r8_z % $(128)), (r8_value + tl.load($(candidate_vto_copy_1_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_lane % $(128))), dtype=tl.int64)), r8_value)
    }
    r8_value = tl.broadcast_to(r8_value, [$(2048)])
    tl.store($(candidate_vcumsum_ptr) + r8_z, r8_value)
    r9_z = tl.arange($(2048))
    r9_value = (tl.load($(candidate_vcumsum_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int64) <= tl.load($(candidate_vwhere_ptr) + ((r9_z / $(128)) % $(16)), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(2048)])
    tl.store($(candidate_vle_ptr) + r9_z, r9_value)
    r10_z = tl.arange($(2048))
    r10_value = (tl.load($(candidate_veq_ptr) + ((((r10_z / $(128)) % $(16)) * $(128)) + (r10_z % $(128))), dtype=tl.int1) & tl.load($(candidate_vle_ptr) + ((((r10_z / $(128)) % $(16)) * $(128)) + (r10_z % $(128))), dtype=tl.int1))
    r10_value = tl.broadcast_to(r10_value, [$(2048)])
    tl.store($(candidate_vbitwise_and_ptr) + r10_z, r10_value)
    r11_z = tl.arange($(2048))
    r11_value = tl.where(tl.load($(candidate_vbitwise_and_ptr) + ((((r11_z / $(128)) % $(16)) * $(128)) + (r11_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.load($(candidate_vto_copy_ptr) + ((((r11_z / $(128)) % $(16)) * $(128)) + (r11_z % $(128))), dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(2048)])
    tl.store($(candidate_vwhere_1_ptr) + r11_z, r11_value)
    r12_z = tl.arange($(2048))
    r12_value = tl.toReal(tl.load($(candidate_vwhere_1_ptr) + (((r12_z % $(16)) * $(128)) + ((r12_z / $(16)) % $(128))), dtype=tl.int64))
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(2048)])
    tl.store($(candidate_vto_copy_3_ptr) + r12_z, r12_value)
    z = tl.arange($(2048))
    value = tl.load($(candidate_vto_copy_3_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(2048)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where(tl.load($(input0_ptr) + (((r0_z % $(128)) * $(16)) + ((r0_z / $(128)) % $(16))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vto_copy_ptr) + r0_z, r0_value)
  }

def candidate0Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate0, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate0Execution

def candidate1 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.full([$(n)], $(0), dtype=tl.int64)
    for r1_lane in range($(128)) {
      r1_value = r1_value + tl.load($(candidate_vto_copy_ptr) + ((r1_z * $(128)) + r1_lane), dtype=tl.int64)
    }
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vsum_1_ptr) + r1_z, r1_value)
  }

def candidate2 (n : Nat) : ComputeKernel :=
  let candidate_vsum_1_ptr : RegionName := "candidate_vsum_1"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(candidate_vsum_1_ptr) + r2_z, dtype=tl.int64) % tl.full([], $(16), dtype=tl.int64))
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vremainder_ptr) + r2_z, r2_value)
  }

def candidate2Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate2 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate2, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vne_ptr : RegionName := "candidate_vne"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(candidate_vremainder_ptr) + r3_z, dtype=tl.int64) != tl.full([], $(0), dtype=tl.int64))
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vne_ptr) + r3_z, r3_value)
  }

def candidate3Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate3, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate3Execution

def candidate4 (n : Nat) : ComputeKernel :=
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vrsub_ptr : RegionName := "candidate_vrsub"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.full([], $(16), dtype=tl.int64) - tl.load($(candidate_vremainder_ptr) + r4_z, dtype=tl.int64))
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vrsub_ptr) + r4_z, r4_value)
  }

def candidate4Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate4 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate4, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate4Execution

def candidate5 (n : Nat) : ComputeKernel :=
  let candidate_vne_ptr : RegionName := "candidate_vne"
  let candidate_vrsub_ptr : RegionName := "candidate_vrsub"
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where(tl.load($(candidate_vne_ptr) + r5_z, dtype=tl.int1), tl.load($(candidate_vrsub_ptr) + r5_z, dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vwhere_ptr) + r5_z, r5_value)
  }

def candidate5Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate5 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate5, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate5Execution

def candidate6 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_veq_ptr : RegionName := "candidate_veq"
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(candidate_vto_copy_ptr) + ((((r6_z / $(128)) % $(16)) * $(128)) + (r6_z % $(128))), dtype=tl.int64) == tl.full([], $(0), dtype=tl.int64))
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_veq_ptr) + r6_z, r6_value)
  }

def candidate6Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate6 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate6, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate6Execution

def candidate7 (n : Nat) : ComputeKernel :=
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r7_z = tl.arange($(n))
    r7_value = tl.where(tl.load($(candidate_veq_ptr) + ((((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.full([], $(0), dtype=tl.int64))
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r7_z, r7_value)
  }

def candidate7Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate7 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate7, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate7Execution

def candidate8 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.broadcast_to(tl.full([], $(0), dtype=tl.int64), [$(n)])
    for r8_lane in range($(128)) {
      r8_value = tl.where(r8_lane <= (r8_z % $(128)), (r8_value + tl.load($(candidate_vto_copy_1_ptr) + ((((r8_z / $(128)) % $(16)) * $(128)) + (r8_lane % $(128))), dtype=tl.int64)), r8_value)
    }
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(candidate_vcumsum_ptr) + r8_z, r8_value)
  }

def candidate9 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_ptr : RegionName := "candidate_vwhere"
  let candidate_vcumsum_ptr : RegionName := "candidate_vcumsum"
  let candidate_vle_ptr : RegionName := "candidate_vle"
  triton {
    r9_z = tl.arange($(n))
    r9_value = (tl.load($(candidate_vcumsum_ptr) + ((((r9_z / $(128)) % $(16)) * $(128)) + (r9_z % $(128))), dtype=tl.int64) <= tl.load($(candidate_vwhere_ptr) + ((r9_z / $(128)) % $(16)), dtype=tl.int64))
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(candidate_vle_ptr) + r9_z, r9_value)
  }

def candidate9Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate9 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate9, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate9Execution

def candidate10 (n : Nat) : ComputeKernel :=
  let candidate_veq_ptr : RegionName := "candidate_veq"
  let candidate_vle_ptr : RegionName := "candidate_vle"
  let candidate_vbitwise_and_ptr : RegionName := "candidate_vbitwise_and"
  triton {
    r10_z = tl.arange($(n))
    r10_value = (tl.load($(candidate_veq_ptr) + ((((r10_z / $(128)) % $(16)) * $(128)) + (r10_z % $(128))), dtype=tl.int1) & tl.load($(candidate_vle_ptr) + ((((r10_z / $(128)) % $(16)) * $(128)) + (r10_z % $(128))), dtype=tl.int1))
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(candidate_vbitwise_and_ptr) + r10_z, r10_value)
  }

def candidate10Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate10 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate10, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate10Execution

def candidate11 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vbitwise_and_ptr : RegionName := "candidate_vbitwise_and"
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  triton {
    r11_z = tl.arange($(n))
    r11_value = tl.where(tl.load($(candidate_vbitwise_and_ptr) + ((((r11_z / $(128)) % $(16)) * $(128)) + (r11_z % $(128))), dtype=tl.int1), tl.full([], $(1), dtype=tl.int64), tl.load($(candidate_vto_copy_ptr) + ((((r11_z / $(128)) % $(16)) * $(128)) + (r11_z % $(128))), dtype=tl.int64))
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(candidate_vwhere_1_ptr) + r11_z, r11_value)
  }

def candidate11Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate11 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate11, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate11Execution

def candidate12 (n : Nat) : ComputeKernel :=
  let candidate_vwhere_1_ptr : RegionName := "candidate_vwhere_1"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    r12_z = tl.arange($(n))
    r12_value = tl.toReal(tl.load($(candidate_vwhere_1_ptr) + (((r12_z % $(16)) * $(128)) + ((r12_z / $(16)) % $(128))), dtype=tl.int64))
    r12_value = r12_value.to(tl.bfloat16)
    r12_value = tl.broadcast_to(r12_value, [$(n)])
    tl.store($(candidate_vto_copy_3_ptr) + r12_z, r12_value)
  }

def candidate12Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate12 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate12, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate12Execution

def candidate13 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vto_copy_3_ptr : RegionName := "candidate_vto_copy_3"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vto_copy_3_ptr) + ((((z / $(16)) % $(128)) * $(16)) + (z % $(16))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate13Execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate13 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate13, ComputeKernel.surfaceBody, run, step, evalExpr, evalComputeOp,
    evalOp_unfold, State.setReg, numeric, numericLt, numericLe, natLt, natLe, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

#axiomsClean candidate13Execution

theorem candidate_stages : (candidateSource).surfaceBody =
  (candidate0 2048).surfaceBody ++ ((candidate1 16).surfaceBody ++ ((candidate2 16).surfaceBody ++ ((candidate3 16).surfaceBody ++ ((candidate4 16).surfaceBody ++ ((candidate5 16).surfaceBody ++ ((candidate6 2048).surfaceBody ++ ((candidate7 2048).surfaceBody ++ ((candidate8 2048).surfaceBody ++ ((candidate9 2048).surfaceBody ++ ((candidate10 2048).surfaceBody ++ ((candidate11 2048).surfaceBody ++ ((candidate12 2048).surfaceBody ++ ((candidate13 2048).surfaceBody))))))))))))) := by rfl

namespace original1Loop

def setup (n : Nat) := (original1 n).surfaceBody.take 2
def body (n : Nat) := match (original1 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (original1 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (original1 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r1_lane" (.constNat 0) (.constNat 128) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run M (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod]
  rfl

def nextValues {α : Type} [Inhabited α] (n lane : Nat) (initial : State α)
    (values : Values α .int [n]) : Values α .int [n] :=
  fun i => values i + Cell.read .int (initial.mem "vto_copy" (i.1.val*128+lane))

def expected {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) : Values α .int [n] :=
  (List.range count).foldl (fun values lane => nextValues n lane initial values) (fun _ => 0)

theorem expected_succ {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) :
    expected n initial (count+1) = nextValues n count initial (expected n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

def bodyExecution {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    {t : State α // run M (body n) (initial.setReg "r1_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,hz,hv]
  rfl

theorem body_z {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r1_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]

theorem body_value {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .int [n] "r1_value" =
      some (nextValues n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,integralMod,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl

theorem body_mem {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def invariant {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) (state : State α) : Prop :=
  state.regs .nat [n] "r1_z" = some (fun i => i.1.val) ∧
  state.regs .int [n] "r1_value" = some (expected n initial count) ∧ state.mem = initial.mem

def completed {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} := by
  have start : invariant n initial 0 (setupExecution M n initial).val := by
    simp [invariant,setupExecution,State.setReg,expected]
  have advance : ∀ k, k<128 → ∀ state, invariant n initial k state →
      ∃ next, run M (body n) (state.setReg "r1_lane" .nat [] (fun _ => k)) = some next ∧ invariant n initial (k+1) next := by
    intro k hk state hv
    let next := bodyExecution M n k state (expected n initial k) hv.1 hv.2.1
    refine ⟨next.val,next.property,body_z M n k state _ hv.1 hv.2.1,?_,(body_mem M n k state _ hv.1 hv.2.1).trans hv.2.2⟩
    have h := body_value M n k state (expected n initial k) hv.1 hv.2.1
    change next.val.regs .int [n] "r1_value" = _
    rw [h,expected_succ]
    unfold nextValues
    rw [hv.2.2]
  exact Classical.choice (show Nonempty {final : State α // range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} from by
    obtain ⟨final,hr,hv⟩ := range_total M "r1_lane" (body n) 128 (invariant n initial) advance 0 (by decide) _ start
    exact ⟨⟨final,hr,hv⟩⟩)

def tailExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    {t : State α // run M (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,store,State.scatter_regs,hz,hv]
  rfl

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original1 n).surfaceBody initial = some final} := by
  let endpoint := completed M n initial
  let final := tailExecution M n endpoint.val (expected n initial 128) endpoint.property.2.1 endpoint.property.2.2.1
  refine ⟨final.val,?_⟩
  rw [decomposition, run_append]
  simp only [(setupExecution M n initial).property, Option.bind_some, List.cons_append,
    List.nil_append, run, step, evalOp_unfold]
  change ((range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val) >>= fun state => run M (tail n) state) = _
  simpa only [endpoint.property.1, Option.bind_some] using final.property

theorem read_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "vsum_1" i.val = Cell.mk .int (expected n initial 128 (i,PUnit.unit)) := by
  simp only [execution,tailExecution]
  exact dense_at n "vsum_1" _ _ i.val i.isLt

theorem frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vsum_1" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [execution,tailExecution]
  rw [dense_frame n "vsum_1" _ _ q offset outside]
  exact congrFun (congrFun (completed M n initial).property.2.2.2 q) offset

#axiomsClean expected_succ
#axiomsClean completed
#axiomsClean execution
#axiomsClean read_at
#axiomsClean frame
end original1Loop

abbrev original1Execution := @original1Loop.execution

namespace original6Loop

def setup (n : Nat) := (original6 n).surfaceBody.take 2
def body (n : Nat) := match (original6 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (original6 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (original6 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r6_lane" (.constNat 0) (.constNat 128) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run M (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod]
  rfl

def nextValues {α : Type} [Inhabited α] (n lane : Nat) (initial : State α)
    (values : Values α .int [n]) : Values α .int [n] :=
  fun i => if lane ≤ i.1.val%128 then values i + Cell.read .int (initial.mem "vto_copy_1" (i.1.val/128%16*128+lane%128)) else values i

def expected {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) : Values α .int [n] :=
  (List.range count).foldl (fun values lane => nextValues n lane initial values) (fun _ => 0)

theorem expected_succ {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) :
    expected n initial (count+1) = nextValues n count initial (expected n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

def bodyExecution {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r6_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r6_value" = some values) :
    {t : State α // run M (body n) (initial.setReg "r6_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,hz,hv]
  rfl

theorem body_z {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r6_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r6_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r6_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]

theorem body_value {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r6_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r6_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .int [n] "r6_value" =
      some (nextValues n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,integralMod,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl

theorem body_mem {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r6_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r6_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def invariant {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) (state : State α) : Prop :=
  state.regs .nat [n] "r6_z" = some (fun i => i.1.val) ∧
  state.regs .int [n] "r6_value" = some (expected n initial count) ∧ state.mem = initial.mem

def completed {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // range M "r6_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} := by
  have start : invariant n initial 0 (setupExecution M n initial).val := by
    simp [invariant,setupExecution,State.setReg,expected]
  have advance : ∀ k, k<128 → ∀ state, invariant n initial k state →
      ∃ next, run M (body n) (state.setReg "r6_lane" .nat [] (fun _ => k)) = some next ∧ invariant n initial (k+1) next := by
    intro k hk state hv
    let next := bodyExecution M n k state (expected n initial k) hv.1 hv.2.1
    refine ⟨next.val,next.property,body_z M n k state _ hv.1 hv.2.1,?_,(body_mem M n k state _ hv.1 hv.2.1).trans hv.2.2⟩
    have h := body_value M n k state (expected n initial k) hv.1 hv.2.1
    change next.val.regs .int [n] "r6_value" = _
    rw [h,expected_succ]
    unfold nextValues
    rw [hv.2.2]
  exact Classical.choice (show Nonempty {final : State α // range M "r6_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} from by
    obtain ⟨final,hr,hv⟩ := range_total M "r6_lane" (body n) 128 (invariant n initial) advance 0 (by decide) _ start
    exact ⟨⟨final,hr,hv⟩⟩)

def tailExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r6_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r6_value" = some values) :
    {t : State α // run M (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,store,State.scatter_regs,hz,hv]
  rfl

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (original6 n).surfaceBody initial = some final} := by
  let endpoint := completed M n initial
  let final := tailExecution M n endpoint.val (expected n initial 128) endpoint.property.2.1 endpoint.property.2.2.1
  refine ⟨final.val,?_⟩
  rw [decomposition, run_append]
  simp only [(setupExecution M n initial).property, Option.bind_some, List.cons_append,
    List.nil_append, run, step, evalOp_unfold]
  change ((range M "r6_lane" 0 128 1 (body n) (setupExecution M n initial).val) >>= fun state => run M (tail n) state) = _
  simpa only [endpoint.property.1, Option.bind_some] using final.property

theorem read_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "vcumsum" i.val = Cell.mk .int (expected n initial 128 (i,PUnit.unit)) := by
  simp only [execution,tailExecution]
  exact dense_at n "vcumsum" _ _ i.val i.isLt

theorem frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcumsum" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [execution,tailExecution]
  rw [dense_frame n "vcumsum" _ _ q offset outside]
  exact congrFun (congrFun (completed M n initial).property.2.2.2 q) offset

#axiomsClean expected_succ
#axiomsClean completed
#axiomsClean execution
#axiomsClean read_at
#axiomsClean frame
end original6Loop

abbrev original6Execution := @original6Loop.execution

namespace candidate1Loop

def setup (n : Nat) := (candidate1 n).surfaceBody.take 2
def body (n : Nat) := match (candidate1 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (candidate1 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (candidate1 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r1_lane" (.constNat 0) (.constNat 128) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run M (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod]
  rfl

def nextValues {α : Type} [Inhabited α] (n lane : Nat) (initial : State α)
    (values : Values α .int [n]) : Values α .int [n] :=
  fun i => values i + Cell.read .int (initial.mem "candidate_vto_copy" (i.1.val*128+lane))

def expected {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) : Values α .int [n] :=
  (List.range count).foldl (fun values lane => nextValues n lane initial values) (fun _ => 0)

theorem expected_succ {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) :
    expected n initial (count+1) = nextValues n count initial (expected n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

def bodyExecution {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    {t : State α // run M (body n) (initial.setReg "r1_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,hz,hv]
  rfl

theorem body_z {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r1_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]

theorem body_value {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .int [n] "r1_value" =
      some (nextValues n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,integralMod,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl

theorem body_mem {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def invariant {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) (state : State α) : Prop :=
  state.regs .nat [n] "r1_z" = some (fun i => i.1.val) ∧
  state.regs .int [n] "r1_value" = some (expected n initial count) ∧ state.mem = initial.mem

def completed {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} := by
  have start : invariant n initial 0 (setupExecution M n initial).val := by
    simp [invariant,setupExecution,State.setReg,expected]
  have advance : ∀ k, k<128 → ∀ state, invariant n initial k state →
      ∃ next, run M (body n) (state.setReg "r1_lane" .nat [] (fun _ => k)) = some next ∧ invariant n initial (k+1) next := by
    intro k hk state hv
    let next := bodyExecution M n k state (expected n initial k) hv.1 hv.2.1
    refine ⟨next.val,next.property,body_z M n k state _ hv.1 hv.2.1,?_,(body_mem M n k state _ hv.1 hv.2.1).trans hv.2.2⟩
    have h := body_value M n k state (expected n initial k) hv.1 hv.2.1
    change next.val.regs .int [n] "r1_value" = _
    rw [h,expected_succ]
    unfold nextValues
    rw [hv.2.2]
  exact Classical.choice (show Nonempty {final : State α // range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} from by
    obtain ⟨final,hr,hv⟩ := range_total M "r1_lane" (body n) 128 (invariant n initial) advance 0 (by decide) _ start
    exact ⟨⟨final,hr,hv⟩⟩)

def tailExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r1_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r1_value" = some values) :
    {t : State α // run M (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,store,State.scatter_regs,hz,hv]
  rfl

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate1 n).surfaceBody initial = some final} := by
  let endpoint := completed M n initial
  let final := tailExecution M n endpoint.val (expected n initial 128) endpoint.property.2.1 endpoint.property.2.2.1
  refine ⟨final.val,?_⟩
  rw [decomposition, run_append]
  simp only [(setupExecution M n initial).property, Option.bind_some, List.cons_append,
    List.nil_append, run, step, evalOp_unfold]
  change ((range M "r1_lane" 0 128 1 (body n) (setupExecution M n initial).val) >>= fun state => run M (tail n) state) = _
  simpa only [endpoint.property.1, Option.bind_some] using final.property

theorem read_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "candidate_vsum_1" i.val = Cell.mk .int (expected n initial 128 (i,PUnit.unit)) := by
  simp only [execution,tailExecution]
  exact dense_at n "candidate_vsum_1" _ _ i.val i.isLt

theorem frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsum_1" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [execution,tailExecution]
  rw [dense_frame n "candidate_vsum_1" _ _ q offset outside]
  exact congrFun (congrFun (completed M n initial).property.2.2.2 q) offset

#axiomsClean expected_succ
#axiomsClean completed
#axiomsClean execution
#axiomsClean read_at
#axiomsClean frame
end candidate1Loop

abbrev candidate1Execution := @candidate1Loop.execution

namespace candidate8Loop

def setup (n : Nat) := (candidate8 n).surfaceBody.take 2
def body (n : Nat) := match (candidate8 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (candidate8 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (candidate8 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r8_lane" (.constNat 0) (.constNat 128) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run M (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod]
  rfl

def nextValues {α : Type} [Inhabited α] (n lane : Nat) (initial : State α)
    (values : Values α .int [n]) : Values α .int [n] :=
  fun i => if lane ≤ i.1.val%128 then values i + Cell.read .int (initial.mem "candidate_vto_copy_1" (i.1.val/128%16*128+lane%128)) else values i

def expected {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) : Values α .int [n] :=
  (List.range count).foldl (fun values lane => nextValues n lane initial values) (fun _ => 0)

theorem expected_succ {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) :
    expected n initial (count+1) = nextValues n count initial (expected n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

def bodyExecution {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r8_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r8_value" = some values) :
    {t : State α // run M (body n) (initial.setReg "r8_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,hz,hv]
  rfl

theorem body_z {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r8_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r8_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r8_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]

theorem body_value {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r8_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r8_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .int [n] "r8_value" =
      some (nextValues n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,integralMod,numeric,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl

theorem body_mem {α : Type} [Inhabited α] (M : Algebra α) (n lane : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r8_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r8_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def invariant {α : Type} [Inhabited α] (n : Nat) (initial : State α) (count : Nat) (state : State α) : Prop :=
  state.regs .nat [n] "r8_z" = some (fun i => i.1.val) ∧
  state.regs .int [n] "r8_value" = some (expected n initial count) ∧ state.mem = initial.mem

def completed {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // range M "r8_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} := by
  have start : invariant n initial 0 (setupExecution M n initial).val := by
    simp [invariant,setupExecution,State.setReg,expected]
  have advance : ∀ k, k<128 → ∀ state, invariant n initial k state →
      ∃ next, run M (body n) (state.setReg "r8_lane" .nat [] (fun _ => k)) = some next ∧ invariant n initial (k+1) next := by
    intro k hk state hv
    let next := bodyExecution M n k state (expected n initial k) hv.1 hv.2.1
    refine ⟨next.val,next.property,body_z M n k state _ hv.1 hv.2.1,?_,(body_mem M n k state _ hv.1 hv.2.1).trans hv.2.2⟩
    have h := body_value M n k state (expected n initial k) hv.1 hv.2.1
    change next.val.regs .int [n] "r8_value" = _
    rw [h,expected_succ]
    unfold nextValues
    rw [hv.2.2]
  exact Classical.choice (show Nonempty {final : State α // range M "r8_lane" 0 128 1 (body n) (setupExecution M n initial).val = some final ∧ invariant n initial 128 final} from by
    obtain ⟨final,hr,hv⟩ := range_total M "r8_lane" (body n) 128 (invariant n initial) advance 0 (by decide) _ start
    exact ⟨⟨final,hr,hv⟩⟩)

def tailExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (values : Values α .int [n])
    (hz : initial.regs .nat [n] "r8_z" = some (fun i => i.1.val))
    (hv : initial.regs .int [n] "r8_value" = some values) :
    {t : State α // run M (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,candidate8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericLt,numericLe,natLt,natLe,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,integralMod,store,State.scatter_regs,hz,hv]
  rfl

def execution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {final : State α // run M (candidate8 n).surfaceBody initial = some final} := by
  let endpoint := completed M n initial
  let final := tailExecution M n endpoint.val (expected n initial 128) endpoint.property.2.1 endpoint.property.2.2.1
  refine ⟨final.val,?_⟩
  rw [decomposition, run_append]
  simp only [(setupExecution M n initial).property, Option.bind_some, List.cons_append,
    List.nil_append, run, step, evalOp_unfold]
  change ((range M "r8_lane" 0 128 1 (body n) (setupExecution M n initial).val) >>= fun state => run M (tail n) state) = _
  simpa only [endpoint.property.1, Option.bind_some] using final.property

theorem read_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (execution M n initial).val.mem "candidate_vcumsum" i.val = Cell.mk .int (expected n initial 128 (i,PUnit.unit)) := by
  simp only [execution,tailExecution]
  exact dense_at n "candidate_vcumsum" _ _ i.val i.isLt

theorem frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vcumsum" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [execution,tailExecution]
  rw [dense_frame n "candidate_vcumsum" _ _ q offset outside]
  exact congrFun (congrFun (completed M n initial).property.2.2.2 q) offset

#axiomsClean expected_succ
#axiomsClean completed
#axiomsClean execution
#axiomsClean read_at
#axiomsClean frame
end candidate8Loop

abbrev candidate8Execution := @candidate8Loop.execution

def truncRem16 (a : Int) : Int := a - if a<0 then -(16*((-a)/16)) else 16*(a/16)
def expertIndex (i : Nat) : Nat := i/128%16*128+i%128

theorem original0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original0Execution M n initial).val.mem "vto_copy" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "input0" (i.val%128*16+i.val/128%16)) then 1 else 0) := by
  simp only [original0Execution]
  rw [dense_at n "vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original0_at

theorem original1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original1Execution M n initial).val.mem "vsum_1" i.val = Cell.mk .int (original1Loop.expected n initial 128 (i,PUnit.unit)) := by
  exact original1Loop.read_at M n initial i
#axiomsClean original1_at

theorem original2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original2Execution M n initial).val.mem "vneg" i.val = Cell.mk .int (-Cell.read .int (initial.mem "vsum_1" (i.val))) := by
  simp only [original2Execution]
  rw [dense_at n "vneg" _ _ i.val i.isLt]
#axiomsClean original2_at

theorem original3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original3Execution M n initial).val.mem "vremainder" i.val = Cell.mk .int (truncRem16 (Cell.read .int (initial.mem "vneg" (i.val)))) := by
  simp only [original3Execution]
  rw [dense_at n "vremainder" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original3_at

theorem original4_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original4Execution M n initial).val.mem "veq" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "vto_copy" (expertIndex i.val)) = 0)) := by
  simp only [original4Execution]
  rw [dense_at n "veq" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original4_at

theorem original5_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original5Execution M n initial).val.mem "vto_copy_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "veq" (expertIndex i.val)) then 1 else 0) := by
  simp only [original5Execution]
  rw [dense_at n "vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original5_at

theorem original6_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original6Execution M n initial).val.mem "vcumsum" i.val = Cell.mk .int (original6Loop.expected n initial 128 (i,PUnit.unit)) := by
  exact original6Loop.read_at M n initial i
#axiomsClean original6_at

theorem original7_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original7Execution M n initial).val.mem "vle" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "vcumsum" (expertIndex i.val)) ≤ Cell.read .int (initial.mem "vremainder" (i.val/128%16)))) := by
  simp only [original7Execution]
  rw [dense_at n "vle" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original7_at

theorem original8_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original8Execution M n initial).val.mem "vbitwise_and" i.val = Cell.mk .bool (Cell.read .bool (initial.mem "veq" (expertIndex i.val)) && Cell.read .bool (initial.mem "vle" (expertIndex i.val))) := by
  simp only [original8Execution]
  rw [dense_at n "vbitwise_and" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original8_at

theorem original9_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original9Execution M n initial).val.mem "vwhere" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "vbitwise_and" (expertIndex i.val)) then 1 else Cell.read .int (initial.mem "vto_copy" (expertIndex i.val))) := by
  simp only [original9Execution]
  rw [dense_at n "vwhere" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original9_at

theorem original10_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original10Execution M n initial).val.mem "vto_copy_2" i.val = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none (Cell.read .int (initial.mem "vwhere" (i.val%16*128+i.val/16%128))))) := by
  simp only [original10Execution]
  rw [dense_at n "vto_copy_2" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original10_at

theorem original11_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (original11Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vto_copy_2" (i.val/16%128*16+i.val%16))) := by
  simp only [original11Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean original11_at

theorem candidate0_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate0Execution M n initial).val.mem "candidate_vto_copy" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "input0" (i.val%128*16+i.val/128%16)) then 1 else 0) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vto_copy" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate0_at

theorem candidate1_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate1Execution M n initial).val.mem "candidate_vsum_1" i.val = Cell.mk .int (candidate1Loop.expected n initial 128 (i,PUnit.unit)) := by
  exact candidate1Loop.read_at M n initial i
#axiomsClean candidate1_at

theorem candidate2_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate2Execution M n initial).val.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem16 (Cell.read .int (initial.mem "candidate_vsum_1" (i.val)))) := by
  simp only [candidate2Execution]
  rw [dense_at n "candidate_vremainder" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate2_at

theorem candidate3_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate3Execution M n initial).val.mem "candidate_vne" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vremainder" (i.val)) ≠ 0)) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vne" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex, decide_not] <;> rfl
#axiomsClean candidate3_at

theorem candidate4_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate4Execution M n initial).val.mem "candidate_vrsub" i.val = Cell.mk .int (16 - Cell.read .int (initial.mem "candidate_vremainder" (i.val))) := by
  simp only [candidate4Execution]
  rw [dense_at n "candidate_vrsub" _ _ i.val i.isLt]
#axiomsClean candidate4_at

theorem candidate5_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate5Execution M n initial).val.mem "candidate_vwhere" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_vne" (i.val)) then Cell.read .int (initial.mem "candidate_vrsub" (i.val)) else 0) := by
  simp only [candidate5Execution]
  rw [dense_at n "candidate_vwhere" _ _ i.val i.isLt]
#axiomsClean candidate5_at

theorem candidate6_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate6Execution M n initial).val.mem "candidate_veq" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vto_copy" (expertIndex i.val)) = 0)) := by
  simp only [candidate6Execution]
  rw [dense_at n "candidate_veq" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate6_at

theorem candidate7_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate7Execution M n initial).val.mem "candidate_vto_copy_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_veq" (expertIndex i.val)) then 1 else 0) := by
  simp only [candidate7Execution]
  rw [dense_at n "candidate_vto_copy_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate7_at

theorem candidate8_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate8Execution M n initial).val.mem "candidate_vcumsum" i.val = Cell.mk .int (candidate8Loop.expected n initial 128 (i,PUnit.unit)) := by
  exact candidate8Loop.read_at M n initial i
#axiomsClean candidate8_at

theorem candidate9_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate9Execution M n initial).val.mem "candidate_vle" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vcumsum" (expertIndex i.val)) ≤ Cell.read .int (initial.mem "candidate_vwhere" (i.val/128%16)))) := by
  simp only [candidate9Execution]
  rw [dense_at n "candidate_vle" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate9_at

theorem candidate10_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate10Execution M n initial).val.mem "candidate_vbitwise_and" i.val = Cell.mk .bool (Cell.read .bool (initial.mem "candidate_veq" (expertIndex i.val)) && Cell.read .bool (initial.mem "candidate_vle" (expertIndex i.val))) := by
  simp only [candidate10Execution]
  rw [dense_at n "candidate_vbitwise_and" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate10_at

theorem candidate11_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate11Execution M n initial).val.mem "candidate_vwhere_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_vbitwise_and" (expertIndex i.val)) then 1 else Cell.read .int (initial.mem "candidate_vto_copy" (expertIndex i.val))) := by
  simp only [candidate11Execution]
  rw [dense_at n "candidate_vwhere_1" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate11_at

theorem candidate12_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate12Execution M n initial).val.mem "candidate_vto_copy_3" i.val = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none (Cell.read .int (initial.mem "candidate_vwhere_1" (i.val%16*128+i.val/16%128))))) := by
  simp only [candidate12Execution]
  rw [dense_at n "candidate_vto_copy_3" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate12_at

theorem candidate13_at {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) (i : Fin n) :
    (candidate13Execution M n initial).val.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vto_copy_3" (i.val/16%128*16+i.val%16))) := by
  simp only [candidate13Execution]
  rw [dense_at n "out" _ _ i.val i.isLt]
  simp only [ofFloat,toFloat,integralMod,expertIndex,truncRem16,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl
#axiomsClean candidate13_at

theorem original0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy" ∨ n≤offset) :
    (original0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original0Execution]
  exact dense_frame n "vto_copy" _ _ q offset outside

theorem original0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_frame M n initial q offset outside

theorem original0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vto_copy" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "input0" (i.val%128*16+i.val/128%16)) then 1 else 0) := by
  have eq : final = (original0Execution M n initial).val := Option.some.inj (executed.symm.trans (original0Execution M n initial).property)
  rw [eq]
  exact original0_at M n initial i

theorem original1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vsum_1" ∨ n≤offset) :
    (original1Execution M n initial).val.mem q offset = initial.mem q offset := by
  exact original1Loop.frame M n initial q offset outside

theorem original1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vsum_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_frame M n initial q offset outside

theorem original1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original1 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vsum_1" i.val = Cell.mk .int (original1Loop.expected n initial 128 (i,PUnit.unit)) := by
  have eq : final = (original1Execution M n initial).val := Option.some.inj (executed.symm.trans (original1Execution M n initial).property)
  rw [eq]
  exact original1_at M n initial i

theorem original2_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vneg" ∨ n≤offset) :
    (original2Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original2Execution]
  exact dense_frame n "vneg" _ _ q offset outside

theorem original2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vneg" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_frame M n initial q offset outside

theorem original2_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original2 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vneg" i.val = Cell.mk .int (-Cell.read .int (initial.mem "vsum_1" (i.val))) := by
  have eq : final = (original2Execution M n initial).val := Option.some.inj (executed.symm.trans (original2Execution M n initial).property)
  rw [eq]
  exact original2_at M n initial i

theorem original3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vremainder" ∨ n≤offset) :
    (original3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original3Execution]
  exact dense_frame n "vremainder" _ _ q offset outside

theorem original3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vremainder" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_frame M n initial q offset outside

theorem original3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vremainder" i.val = Cell.mk .int (truncRem16 (Cell.read .int (initial.mem "vneg" (i.val)))) := by
  have eq : final = (original3Execution M n initial).val := Option.some.inj (executed.symm.trans (original3Execution M n initial).property)
  rw [eq]
  exact original3_at M n initial i

theorem original4_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"veq" ∨ n≤offset) :
    (original4Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original4Execution]
  exact dense_frame n "veq" _ _ q offset outside

theorem original4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"veq" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_frame M n initial q offset outside

theorem original4_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original4 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "veq" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "vto_copy" (expertIndex i.val)) = 0)) := by
  have eq : final = (original4Execution M n initial).val := Option.some.inj (executed.symm.trans (original4Execution M n initial).property)
  rw [eq]
  exact original4_at M n initial i

theorem original5_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_1" ∨ n≤offset) :
    (original5Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original5Execution]
  exact dense_frame n "vto_copy_1" _ _ q offset outside

theorem original5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_frame M n initial q offset outside

theorem original5_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vto_copy_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "veq" (expertIndex i.val)) then 1 else 0) := by
  have eq : final = (original5Execution M n initial).val := Option.some.inj (executed.symm.trans (original5Execution M n initial).property)
  rw [eq]
  exact original5_at M n initial i

theorem original6_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vcumsum" ∨ n≤offset) :
    (original6Execution M n initial).val.mem q offset = initial.mem q offset := by
  exact original6Loop.frame M n initial q offset outside

theorem original6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vcumsum" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original6Execution M n initial).val := Option.some.inj (executed.symm.trans (original6Execution M n initial).property)
  rw [eq]
  exact original6_frame M n initial q offset outside

theorem original6_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original6 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vcumsum" i.val = Cell.mk .int (original6Loop.expected n initial 128 (i,PUnit.unit)) := by
  have eq : final = (original6Execution M n initial).val := Option.some.inj (executed.symm.trans (original6Execution M n initial).property)
  rw [eq]
  exact original6_at M n initial i

theorem original7_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vle" ∨ n≤offset) :
    (original7Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original7Execution]
  exact dense_frame n "vle" _ _ q offset outside

theorem original7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original7 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vle" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original7Execution M n initial).val := Option.some.inj (executed.symm.trans (original7Execution M n initial).property)
  rw [eq]
  exact original7_frame M n initial q offset outside

theorem original7_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original7 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vle" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "vcumsum" (expertIndex i.val)) ≤ Cell.read .int (initial.mem "vremainder" (i.val/128%16)))) := by
  have eq : final = (original7Execution M n initial).val := Option.some.inj (executed.symm.trans (original7Execution M n initial).property)
  rw [eq]
  exact original7_at M n initial i

theorem original8_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vbitwise_and" ∨ n≤offset) :
    (original8Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original8Execution]
  exact dense_frame n "vbitwise_and" _ _ q offset outside

theorem original8_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original8 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vbitwise_and" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original8Execution M n initial).val := Option.some.inj (executed.symm.trans (original8Execution M n initial).property)
  rw [eq]
  exact original8_frame M n initial q offset outside

theorem original8_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original8 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vbitwise_and" i.val = Cell.mk .bool (Cell.read .bool (initial.mem "veq" (expertIndex i.val)) && Cell.read .bool (initial.mem "vle" (expertIndex i.val))) := by
  have eq : final = (original8Execution M n initial).val := Option.some.inj (executed.symm.trans (original8Execution M n initial).property)
  rw [eq]
  exact original8_at M n initial i

theorem original9_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vwhere" ∨ n≤offset) :
    (original9Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original9Execution]
  exact dense_frame n "vwhere" _ _ q offset outside

theorem original9_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original9 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vwhere" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original9Execution M n initial).val := Option.some.inj (executed.symm.trans (original9Execution M n initial).property)
  rw [eq]
  exact original9_frame M n initial q offset outside

theorem original9_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original9 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vwhere" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "vbitwise_and" (expertIndex i.val)) then 1 else Cell.read .int (initial.mem "vto_copy" (expertIndex i.val))) := by
  have eq : final = (original9Execution M n initial).val := Option.some.inj (executed.symm.trans (original9Execution M n initial).property)
  rw [eq]
  exact original9_at M n initial i

theorem original10_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_2" ∨ n≤offset) :
    (original10Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original10Execution]
  exact dense_frame n "vto_copy_2" _ _ q offset outside

theorem original10_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original10 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_2" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original10Execution M n initial).val := Option.some.inj (executed.symm.trans (original10Execution M n initial).property)
  rw [eq]
  exact original10_frame M n initial q offset outside

theorem original10_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original10 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "vto_copy_2" i.val = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none (Cell.read .int (initial.mem "vwhere" (i.val%16*128+i.val/16%128))))) := by
  have eq : final = (original10Execution M n initial).val := Option.some.inj (executed.symm.trans (original10Execution M n initial).property)
  rw [eq]
  exact original10_at M n initial i

theorem original11_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (original11Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [original11Execution]
  exact dense_frame n "out" _ _ q offset outside

theorem original11_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original11 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (original11Execution M n initial).val := Option.some.inj (executed.symm.trans (original11Execution M n initial).property)
  rw [eq]
  exact original11_frame M n initial q offset outside

theorem original11_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (original11 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "vto_copy_2" (i.val/16%128*16+i.val%16))) := by
  have eq : final = (original11Execution M n initial).val := Option.some.inj (executed.symm.trans (original11Execution M n initial).property)
  rw [eq]
  exact original11_at M n initial i

structure OriginalTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  s7 : State α
  s8 : State α
  s9 : State α
  s10 : State α
  s11 : State α
  h0 : run M (original0 2048).surfaceBody initial = some s0
  h1 : run M (original1 16).surfaceBody s0 = some s1
  h2 : run M (original2 16).surfaceBody s1 = some s2
  h3 : run M (original3 16).surfaceBody s2 = some s3
  h4 : run M (original4 2048).surfaceBody s3 = some s4
  h5 : run M (original5 2048).surfaceBody s4 = some s5
  h6 : run M (original6 2048).surfaceBody s5 = some s6
  h7 : run M (original7 2048).surfaceBody s6 = some s7
  h8 : run M (original8 2048).surfaceBody s7 = some s8
  h9 : run M (original9 2048).surfaceBody s8 = some s9
  h10 : run M (original10 2048).surfaceBody s9 = some s10
  h11 : run M (original11 2048).surfaceBody s10 = some s11

def originalTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) : OriginalTrace M initial := by
  obtain ⟨s0,h0⟩ := original0Execution M 2048 initial
  obtain ⟨s1,h1⟩ := original1Execution M 16 s0
  obtain ⟨s2,h2⟩ := original2Execution M 16 s1
  obtain ⟨s3,h3⟩ := original3Execution M 16 s2
  obtain ⟨s4,h4⟩ := original4Execution M 2048 s3
  obtain ⟨s5,h5⟩ := original5Execution M 2048 s4
  obtain ⟨s6,h6⟩ := original6Execution M 2048 s5
  obtain ⟨s7,h7⟩ := original7Execution M 2048 s6
  obtain ⟨s8,h8⟩ := original8Execution M 2048 s7
  obtain ⟨s9,h9⟩ := original9Execution M 2048 s8
  obtain ⟨s10,h10⟩ := original10Execution M 2048 s9
  obtain ⟨s11,h11⟩ := original11Execution M 2048 s10
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩

theorem original_trace_run {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) : run M (originalSource).surfaceBody initial = some t.s11 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  rw [run_append,t.h7]
  simp only [Option.bind_some]
  rw [run_append,t.h8]
  simp only [Option.bind_some]
  rw [run_append,t.h9]
  simp only [Option.bind_some]
  rw [run_append,t.h10]
  simp only [Option.bind_some]
  exact t.h11

#axiomsClean original_trace_run

theorem candidate0_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ n≤offset) :
    (candidate0Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate0Execution]
  exact dense_frame n "candidate_vto_copy" _ _ q offset outside

theorem candidate0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_frame M n initial q offset outside

theorem candidate0_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vto_copy" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "input0" (i.val%128*16+i.val/128%16)) then 1 else 0) := by
  have eq : final = (candidate0Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate0Execution M n initial).property)
  rw [eq]
  exact candidate0_at M n initial i

theorem candidate1_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsum_1" ∨ n≤offset) :
    (candidate1Execution M n initial).val.mem q offset = initial.mem q offset := by
  exact candidate1Loop.frame M n initial q offset outside

theorem candidate1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsum_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate1Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M n initial).property)
  rw [eq]
  exact candidate1_frame M n initial q offset outside

theorem candidate1_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate1 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vsum_1" i.val = Cell.mk .int (candidate1Loop.expected n initial 128 (i,PUnit.unit)) := by
  have eq : final = (candidate1Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate1Execution M n initial).property)
  rw [eq]
  exact candidate1_at M n initial i

theorem candidate2_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ n≤offset) :
    (candidate2Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate2Execution]
  exact dense_frame n "candidate_vremainder" _ _ q offset outside

theorem candidate2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate2Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M n initial).property)
  rw [eq]
  exact candidate2_frame M n initial q offset outside

theorem candidate2_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate2 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem16 (Cell.read .int (initial.mem "candidate_vsum_1" (i.val)))) := by
  have eq : final = (candidate2Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate2Execution M n initial).property)
  rw [eq]
  exact candidate2_at M n initial i

theorem candidate3_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vne" ∨ n≤offset) :
    (candidate3Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vne" _ _ q offset outside

theorem candidate3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vne" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_frame M n initial q offset outside

theorem candidate3_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate3 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vne" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vremainder" (i.val)) ≠ 0)) := by
  have eq : final = (candidate3Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate3Execution M n initial).property)
  rw [eq]
  exact candidate3_at M n initial i

theorem candidate4_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vrsub" ∨ n≤offset) :
    (candidate4Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate4Execution]
  exact dense_frame n "candidate_vrsub" _ _ q offset outside

theorem candidate4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vrsub" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate4Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate4Execution M n initial).property)
  rw [eq]
  exact candidate4_frame M n initial q offset outside

theorem candidate4_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate4 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vrsub" i.val = Cell.mk .int (16 - Cell.read .int (initial.mem "candidate_vremainder" (i.val))) := by
  have eq : final = (candidate4Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate4Execution M n initial).property)
  rw [eq]
  exact candidate4_at M n initial i

theorem candidate5_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere" ∨ n≤offset) :
    (candidate5Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate5Execution]
  exact dense_frame n "candidate_vwhere" _ _ q offset outside

theorem candidate5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate5Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate5Execution M n initial).property)
  rw [eq]
  exact candidate5_frame M n initial q offset outside

theorem candidate5_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate5 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vwhere" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_vne" (i.val)) then Cell.read .int (initial.mem "candidate_vrsub" (i.val)) else 0) := by
  have eq : final = (candidate5Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate5Execution M n initial).property)
  rw [eq]
  exact candidate5_at M n initial i

theorem candidate6_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_veq" ∨ n≤offset) :
    (candidate6Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate6Execution]
  exact dense_frame n "candidate_veq" _ _ q offset outside

theorem candidate6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_veq" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate6Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate6Execution M n initial).property)
  rw [eq]
  exact candidate6_frame M n initial q offset outside

theorem candidate6_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate6 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_veq" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vto_copy" (expertIndex i.val)) = 0)) := by
  have eq : final = (candidate6Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate6Execution M n initial).property)
  rw [eq]
  exact candidate6_at M n initial i

theorem candidate7_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_1" ∨ n≤offset) :
    (candidate7Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate7Execution]
  exact dense_frame n "candidate_vto_copy_1" _ _ q offset outside

theorem candidate7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate7 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate7Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate7Execution M n initial).property)
  rw [eq]
  exact candidate7_frame M n initial q offset outside

theorem candidate7_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate7 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vto_copy_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_veq" (expertIndex i.val)) then 1 else 0) := by
  have eq : final = (candidate7Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate7Execution M n initial).property)
  rw [eq]
  exact candidate7_at M n initial i

theorem candidate8_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vcumsum" ∨ n≤offset) :
    (candidate8Execution M n initial).val.mem q offset = initial.mem q offset := by
  exact candidate8Loop.frame M n initial q offset outside

theorem candidate8_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate8 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vcumsum" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate8Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate8Execution M n initial).property)
  rw [eq]
  exact candidate8_frame M n initial q offset outside

theorem candidate8_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate8 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vcumsum" i.val = Cell.mk .int (candidate8Loop.expected n initial 128 (i,PUnit.unit)) := by
  have eq : final = (candidate8Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate8Execution M n initial).property)
  rw [eq]
  exact candidate8_at M n initial i

theorem candidate9_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vle" ∨ n≤offset) :
    (candidate9Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate9Execution]
  exact dense_frame n "candidate_vle" _ _ q offset outside

theorem candidate9_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate9 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vle" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate9Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate9Execution M n initial).property)
  rw [eq]
  exact candidate9_frame M n initial q offset outside

theorem candidate9_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate9 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vle" i.val = Cell.mk .bool (decide (Cell.read .int (initial.mem "candidate_vcumsum" (expertIndex i.val)) ≤ Cell.read .int (initial.mem "candidate_vwhere" (i.val/128%16)))) := by
  have eq : final = (candidate9Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate9Execution M n initial).property)
  rw [eq]
  exact candidate9_at M n initial i

theorem candidate10_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vbitwise_and" ∨ n≤offset) :
    (candidate10Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate10Execution]
  exact dense_frame n "candidate_vbitwise_and" _ _ q offset outside

theorem candidate10_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate10 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vbitwise_and" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate10Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate10Execution M n initial).property)
  rw [eq]
  exact candidate10_frame M n initial q offset outside

theorem candidate10_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate10 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vbitwise_and" i.val = Cell.mk .bool (Cell.read .bool (initial.mem "candidate_veq" (expertIndex i.val)) && Cell.read .bool (initial.mem "candidate_vle" (expertIndex i.val))) := by
  have eq : final = (candidate10Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate10Execution M n initial).property)
  rw [eq]
  exact candidate10_at M n initial i

theorem candidate11_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere_1" ∨ n≤offset) :
    (candidate11Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate11Execution]
  exact dense_frame n "candidate_vwhere_1" _ _ q offset outside

theorem candidate11_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate11 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vwhere_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate11Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate11Execution M n initial).property)
  rw [eq]
  exact candidate11_frame M n initial q offset outside

theorem candidate11_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate11 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vwhere_1" i.val = Cell.mk .int (if Cell.read .bool (initial.mem "candidate_vbitwise_and" (expertIndex i.val)) then 1 else Cell.read .int (initial.mem "candidate_vto_copy" (expertIndex i.val))) := by
  have eq : final = (candidate11Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate11Execution M n initial).property)
  rw [eq]
  exact candidate11_at M n initial i

theorem candidate12_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_3" ∨ n≤offset) :
    (candidate12Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate12Execution]
  exact dense_frame n "candidate_vto_copy_3" _ _ q offset outside

theorem candidate12_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate12 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_3" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate12Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate12Execution M n initial).property)
  rw [eq]
  exact candidate12_frame M n initial q offset outside

theorem candidate12_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate12 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vto_copy_3" i.val = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none (Cell.read .int (initial.mem "candidate_vwhere_1" (i.val%16*128+i.val/16%128))))) := by
  have eq : final = (candidate12Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate12Execution M n initial).property)
  rw [eq]
  exact candidate12_at M n initial i

theorem candidate13_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    (candidate13Execution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidate13Execution]
  exact dense_frame n "out" _ _ q offset outside

theorem candidate13_frame_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate13 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have eq : final = (candidate13Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate13Execution M n initial).property)
  rw [eq]
  exact candidate13_frame M n initial q offset outside

theorem candidate13_at_run {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial final : State α)
    (executed : run M (candidate13 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "out" i.val = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vto_copy_3" (i.val/16%128*16+i.val%16))) := by
  have eq : final = (candidate13Execution M n initial).val := Option.some.inj (executed.symm.trans (candidate13Execution M n initial).property)
  rw [eq]
  exact candidate13_at M n initial i

structure CandidateTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) where
  s0 : State α
  s1 : State α
  s2 : State α
  s3 : State α
  s4 : State α
  s5 : State α
  s6 : State α
  s7 : State α
  s8 : State α
  s9 : State α
  s10 : State α
  s11 : State α
  s12 : State α
  s13 : State α
  h0 : run M (candidate0 2048).surfaceBody initial = some s0
  h1 : run M (candidate1 16).surfaceBody s0 = some s1
  h2 : run M (candidate2 16).surfaceBody s1 = some s2
  h3 : run M (candidate3 16).surfaceBody s2 = some s3
  h4 : run M (candidate4 16).surfaceBody s3 = some s4
  h5 : run M (candidate5 16).surfaceBody s4 = some s5
  h6 : run M (candidate6 2048).surfaceBody s5 = some s6
  h7 : run M (candidate7 2048).surfaceBody s6 = some s7
  h8 : run M (candidate8 2048).surfaceBody s7 = some s8
  h9 : run M (candidate9 2048).surfaceBody s8 = some s9
  h10 : run M (candidate10 2048).surfaceBody s9 = some s10
  h11 : run M (candidate11 2048).surfaceBody s10 = some s11
  h12 : run M (candidate12 2048).surfaceBody s11 = some s12
  h13 : run M (candidate13 2048).surfaceBody s12 = some s13

def candidateTrace {α : Type} [Inhabited α] (M : Algebra α) (initial : State α) : CandidateTrace M initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution M 2048 initial
  obtain ⟨s1,h1⟩ := candidate1Execution M 16 s0
  obtain ⟨s2,h2⟩ := candidate2Execution M 16 s1
  obtain ⟨s3,h3⟩ := candidate3Execution M 16 s2
  obtain ⟨s4,h4⟩ := candidate4Execution M 16 s3
  obtain ⟨s5,h5⟩ := candidate5Execution M 16 s4
  obtain ⟨s6,h6⟩ := candidate6Execution M 2048 s5
  obtain ⟨s7,h7⟩ := candidate7Execution M 2048 s6
  obtain ⟨s8,h8⟩ := candidate8Execution M 2048 s7
  obtain ⟨s9,h9⟩ := candidate9Execution M 2048 s8
  obtain ⟨s10,h10⟩ := candidate10Execution M 2048 s9
  obtain ⟨s11,h11⟩ := candidate11Execution M 2048 s10
  obtain ⟨s12,h12⟩ := candidate12Execution M 2048 s11
  obtain ⟨s13,h13⟩ := candidate13Execution M 2048 s12
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩

theorem candidate_trace_run {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) : run M (candidateSource).surfaceBody initial = some t.s13 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  rw [run_append,t.h3]
  simp only [Option.bind_some]
  rw [run_append,t.h4]
  simp only [Option.bind_some]
  rw [run_append,t.h5]
  simp only [Option.bind_some]
  rw [run_append,t.h6]
  simp only [Option.bind_some]
  rw [run_append,t.h7]
  simp only [Option.bind_some]
  rw [run_append,t.h8]
  simp only [Option.bind_some]
  rw [run_append,t.h9]
  simp only [Option.bind_some]
  rw [run_append,t.h10]
  simp only [Option.bind_some]
  rw [run_append,t.h11]
  simp only [Option.bind_some]
  rw [run_append,t.h12]
  simp only [Option.bind_some]
  exact t.h13

#axiomsClean candidate_trace_run

theorem original1_sparse_count {α : Type} [Inhabited α] (initial : State α)
    (pattern : ∀ k, k<128 → Cell.read .int (initial.mem "vto_copy" k) = if k=0 then 1 else 0)
    (count : Nat) (bounded : count≤128) :
    original1Loop.expected 16 initial count ((0 : Fin 16),PUnit.unit) = if count=0 then 0 else 1 := by
  induction count with
  | zero => rfl
  | succ k ih =>
    have hk : k<128 := by omega
    rw [original1Loop.expected_succ]
    simp only [original1Loop.nextValues,Fin.val_zero,Nat.zero_mul,Nat.zero_add]
    rw [pattern k hk,ih (by omega)]
    by_cases first : k = 0 <;> simp [first]
#axiomsClean original1_sparse_count

theorem candidate1_sparse_count {α : Type} [Inhabited α] (initial : State α)
    (pattern : ∀ k, k<128 → Cell.read .int (initial.mem "candidate_vto_copy" k) = if k=0 then 1 else 0)
    (count : Nat) (bounded : count≤128) :
    candidate1Loop.expected 16 initial count ((0 : Fin 16),PUnit.unit) = if count=0 then 0 else 1 := by
  induction count with
  | zero => rfl
  | succ k ih =>
    have hk : k<128 := by omega
    rw [candidate1Loop.expected_succ]
    simp only [candidate1Loop.nextValues,Fin.val_zero,Nat.zero_mul,Nat.zero_add]
    rw [pattern k hk,ih (by omega)]
    by_cases first : k = 0 <;> simp [first]
#axiomsClean candidate1_sparse_count

theorem original6_sparse_prefix {α : Type} [Inhabited α] (initial : State α)
    (first : Cell.read .int (initial.mem "vto_copy_1" 0)=0)
    (second : Cell.read .int (initial.mem "vto_copy_1" 1)=1)
    (count : Nat) :
    original6Loop.expected 2048 initial count ((1 : Fin 2048),PUnit.unit) = if 2≤count then 1 else 0 := by
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [original6Loop.expected_succ]
    simp only [original6Loop.nextValues]
    by_cases small : k≤1
    · interval_cases k <;> norm_num [first,second,ih]
    · have large : 2≤k := by omega
      have nope : ¬k≤1 := small
      simp only [show (1 : Fin 2048).val=1 by rfl] at *
      norm_num [nope,large,ih] <;> omega
#axiomsClean original6_sparse_prefix

theorem candidate8_sparse_prefix {α : Type} [Inhabited α] (initial : State α)
    (first : Cell.read .int (initial.mem "candidate_vto_copy_1" 0)=0)
    (second : Cell.read .int (initial.mem "candidate_vto_copy_1" 1)=1)
    (count : Nat) :
    candidate8Loop.expected 2048 initial count ((1 : Fin 2048),PUnit.unit) = if 2≤count then 1 else 0 := by
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [candidate8Loop.expected_succ]
    simp only [candidate8Loop.nextValues]
    by_cases small : k≤1
    · interval_cases k <;> norm_num [first,second,ih]
    · have large : 2≤k := by omega
      have nope : ¬k≤1 := small
      simp only [show (1 : Fin 2048).val=1 by rfl] at *
      norm_num [nope,large,ih] <;> omega
#axiomsClean candidate8_sparse_prefix

theorem original_read_4_vto_copy {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) (offset : Nat) :
    t.s3.mem "vto_copy" offset = t.s0.mem "vto_copy" offset := by
  rw [original3_frame_run M 16 t.s2 t.s3 t.h3 "vto_copy" offset (Or.inl (by decide)),
    original2_frame_run M 16 t.s1 t.s2 t.h2 "vto_copy" offset (Or.inl (by decide)),
    original1_frame_run M 16 t.s0 t.s1 t.h1 "vto_copy" offset (Or.inl (by decide))]

theorem original_read_7_vremainder {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) (offset : Nat) :
    t.s6.mem "vremainder" offset = t.s3.mem "vremainder" offset := by
  rw [original6_frame_run M 2048 t.s5 t.s6 t.h6 "vremainder" offset (Or.inl (by decide)),
    original5_frame_run M 2048 t.s4 t.s5 t.h5 "vremainder" offset (Or.inl (by decide)),
    original4_frame_run M 2048 t.s3 t.s4 t.h4 "vremainder" offset (Or.inl (by decide))]

theorem original_read_8_veq {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) (offset : Nat) :
    t.s7.mem "veq" offset = t.s4.mem "veq" offset := by
  rw [original7_frame_run M 2048 t.s6 t.s7 t.h7 "veq" offset (Or.inl (by decide)),
    original6_frame_run M 2048 t.s5 t.s6 t.h6 "veq" offset (Or.inl (by decide)),
    original5_frame_run M 2048 t.s4 t.s5 t.h5 "veq" offset (Or.inl (by decide))]

theorem original_read_9_vto_copy {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : OriginalTrace M initial) (offset : Nat) :
    t.s8.mem "vto_copy" offset = t.s0.mem "vto_copy" offset := by
  rw [original8_frame_run M 2048 t.s7 t.s8 t.h8 "vto_copy" offset (Or.inl (by decide)),
    original7_frame_run M 2048 t.s6 t.s7 t.h7 "vto_copy" offset (Or.inl (by decide)),
    original6_frame_run M 2048 t.s5 t.s6 t.h6 "vto_copy" offset (Or.inl (by decide)),
    original5_frame_run M 2048 t.s4 t.s5 t.h5 "vto_copy" offset (Or.inl (by decide)),
    original4_frame_run M 2048 t.s3 t.s4 t.h4 "vto_copy" offset (Or.inl (by decide)),
    original3_frame_run M 16 t.s2 t.s3 t.h3 "vto_copy" offset (Or.inl (by decide)),
    original2_frame_run M 16 t.s1 t.s2 t.h2 "vto_copy" offset (Or.inl (by decide)),
    original1_frame_run M 16 t.s0 t.s1 t.h1 "vto_copy" offset (Or.inl (by decide))]

theorem original_sparse_output {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (input : ∀ k, k<2048 → Cell.read .bool (initial.mem "input0" k) = decide (k=0))
    (t : OriginalTrace M initial) :
    t.s11.mem "out" 16 = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none 0)) := by
  have converted : ∀ k, k<128 → Cell.read .int (t.s0.mem "vto_copy" k) = if k=0 then 1 else 0 := by
    intro k hk
    rw [original0_at_run M 2048 initial t.s0 t.h0 (⟨k,by omega⟩ : Fin 2048)]
    simp only [Cell.read_same]
    have index : k%128*16+k/128%16=k*16 := by omega
    have bounded : k*16<2048 := by omega
    simp only [index,input (k*16) bounded]
    have iff : k*16=0 ↔ k=0 := by omega
    simp only [iff,decide_eq_true_eq]
  have sum : t.s1.mem "vsum_1" 0 = Cell.mk .int 1 := by
    have readback := original1_at_run M 16 t.s0 t.s1 t.h1 (0 : Fin 16)
    refine readback.trans ?_
    rw [original1_sparse_count t.s0 converted 128 (by decide)]
    rfl
  have neg : t.s2.mem "vneg" 0 = Cell.mk .int (-1) := by
    have readback := original2_at_run M 16 t.s1 t.s2 t.h2 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [sum, Cell.read_same, truncRem16]
  have remainder : t.s3.mem "vremainder" 0 = Cell.mk .int (-1) := by
    have readback := original3_at_run M 16 t.s2 t.s3 t.h3 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [neg, Cell.read_same, truncRem16]
  have flag0 : t.s4.mem "veq" 0 = Cell.mk .bool Bool.false := by
    have readback := original4_at_run M 2048 t.s3 t.s4 t.h4 (0 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [original_read_4_vto_copy M initial t _]
    simp [converted 0 (by decide), Cell.read_same, truncRem16]
  have flag1 : t.s4.mem "veq" 1 = Cell.mk .bool Bool.true := by
    have readback := original4_at_run M 2048 t.s3 t.s4 t.h4 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [original_read_4_vto_copy M initial t _]
    simp [converted 1 (by decide), Cell.read_same, truncRem16]
  have count0 : t.s5.mem "vto_copy_1" 0 = Cell.mk .int 0 := by
    have readback := original5_at_run M 2048 t.s4 t.s5 t.h5 (0 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [flag0, Cell.read_same, truncRem16]
  have count1 : t.s5.mem "vto_copy_1" 1 = Cell.mk .int 1 := by
    have readback := original5_at_run M 2048 t.s4 t.s5 t.h5 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [flag1, Cell.read_same, truncRem16]
  have prefixCount : t.s6.mem "vcumsum" 1 = Cell.mk .int 1 := by
    have readback := original6_at_run M 2048 t.s5 t.s6 t.h6 (1 : Fin 2048)
    refine readback.trans ?_
    have first : Cell.read .int (t.s5.mem "vto_copy_1" 0)=0 := by simp [count0,Cell.read_same]
    have second : Cell.read .int (t.s5.mem "vto_copy_1" 1)=1 := by simp [count1,Cell.read_same]
    rw [original6_sparse_prefix t.s5 first second 128]
    rfl
  have le : t.s7.mem "vle" 1 = Cell.mk .bool Bool.false := by
    have readback := original7_at_run M 2048 t.s6 t.s7 t.h7 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [original_read_7_vremainder M initial t _]
    simp [prefixCount, remainder, Cell.read_same, truncRem16]
  have both : t.s8.mem "vbitwise_and" 1 = Cell.mk .bool Bool.false := by
    have readback := original8_at_run M 2048 t.s7 t.s8 t.h8 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [original_read_8_veq M initial t _]
    simp [flag1, le, Cell.read_same, truncRem16]
  have selected : t.s9.mem "vwhere" 1 = Cell.mk .int 0 := by
    have readback := original9_at_run M 2048 t.s8 t.s9 t.h9 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [original_read_9_vto_copy M initial t _]
    simp [both, converted 1 (by decide), Cell.read_same, truncRem16]
  have cast : t.s10.mem "vto_copy_2" 16 = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none 0)) := by
    have readback := original10_at_run M 2048 t.s9 t.s10 t.h10 (16 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [selected, Cell.read_same, truncRem16]
  have readback := original11_at_run M 2048 t.s10 t.s11 t.h11 (16 : Fin 2048)
  refine readback.trans ?_
  simpa only [Cell.read_same] using
    congrArg (fun c : Cell α => Cell.mk .bf16 (c.read .bf16)) cast
#axiomsClean original_sparse_output

theorem candidate_read_4_candidate_vremainder {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s3.mem "candidate_vremainder" offset = t.s2.mem "candidate_vremainder" offset := by
  rw [candidate3_frame_run M 16 t.s2 t.s3 t.h3 "candidate_vremainder" offset (Or.inl (by decide))]

theorem candidate_read_5_candidate_vne {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s4.mem "candidate_vne" offset = t.s3.mem "candidate_vne" offset := by
  rw [candidate4_frame_run M 16 t.s3 t.s4 t.h4 "candidate_vne" offset (Or.inl (by decide))]

theorem candidate_read_6_candidate_vto_copy {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s5.mem "candidate_vto_copy" offset = t.s0.mem "candidate_vto_copy" offset := by
  rw [candidate5_frame_run M 16 t.s4 t.s5 t.h5 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate4_frame_run M 16 t.s3 t.s4 t.h4 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate3_frame_run M 16 t.s2 t.s3 t.h3 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate2_frame_run M 16 t.s1 t.s2 t.h2 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate1_frame_run M 16 t.s0 t.s1 t.h1 "candidate_vto_copy" offset (Or.inl (by decide))]

theorem candidate_read_9_candidate_vwhere {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s8.mem "candidate_vwhere" offset = t.s5.mem "candidate_vwhere" offset := by
  rw [candidate8_frame_run M 2048 t.s7 t.s8 t.h8 "candidate_vwhere" offset (Or.inl (by decide)),
    candidate7_frame_run M 2048 t.s6 t.s7 t.h7 "candidate_vwhere" offset (Or.inl (by decide)),
    candidate6_frame_run M 2048 t.s5 t.s6 t.h6 "candidate_vwhere" offset (Or.inl (by decide))]

theorem candidate_read_10_candidate_veq {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s9.mem "candidate_veq" offset = t.s6.mem "candidate_veq" offset := by
  rw [candidate9_frame_run M 2048 t.s8 t.s9 t.h9 "candidate_veq" offset (Or.inl (by decide)),
    candidate8_frame_run M 2048 t.s7 t.s8 t.h8 "candidate_veq" offset (Or.inl (by decide)),
    candidate7_frame_run M 2048 t.s6 t.s7 t.h7 "candidate_veq" offset (Or.inl (by decide))]

theorem candidate_read_11_candidate_vto_copy {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (t : CandidateTrace M initial) (offset : Nat) :
    t.s10.mem "candidate_vto_copy" offset = t.s0.mem "candidate_vto_copy" offset := by
  rw [candidate10_frame_run M 2048 t.s9 t.s10 t.h10 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate9_frame_run M 2048 t.s8 t.s9 t.h9 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate8_frame_run M 2048 t.s7 t.s8 t.h8 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate7_frame_run M 2048 t.s6 t.s7 t.h7 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate6_frame_run M 2048 t.s5 t.s6 t.h6 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate5_frame_run M 16 t.s4 t.s5 t.h5 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate4_frame_run M 16 t.s3 t.s4 t.h4 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate3_frame_run M 16 t.s2 t.s3 t.h3 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate2_frame_run M 16 t.s1 t.s2 t.h2 "candidate_vto_copy" offset (Or.inl (by decide)),
    candidate1_frame_run M 16 t.s0 t.s1 t.h1 "candidate_vto_copy" offset (Or.inl (by decide))]

theorem candidate_sparse_output {α : Type} [Inhabited α] (M : Algebra α) (initial : State α)
    (input : ∀ k, k<2048 → Cell.read .bool (initial.mem "input0" k) = decide (k=0))
    (t : CandidateTrace M initial) :
    t.s13.mem "out" 16 = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none 1)) := by
  have converted : ∀ k, k<128 → Cell.read .int (t.s0.mem "candidate_vto_copy" k) = if k=0 then 1 else 0 := by
    intro k hk
    rw [candidate0_at_run M 2048 initial t.s0 t.h0 (⟨k,by omega⟩ : Fin 2048)]
    simp only [Cell.read_same]
    have index : k%128*16+k/128%16=k*16 := by omega
    have bounded : k*16<2048 := by omega
    simp only [index,input (k*16) bounded]
    have iff : k*16=0 ↔ k=0 := by omega
    simp only [iff,decide_eq_true_eq]
  have sum : t.s1.mem "candidate_vsum_1" 0 = Cell.mk .int 1 := by
    have readback := candidate1_at_run M 16 t.s0 t.s1 t.h1 (0 : Fin 16)
    refine readback.trans ?_
    rw [candidate1_sparse_count t.s0 converted 128 (by decide)]
    rfl
  have remainder : t.s2.mem "candidate_vremainder" 0 = Cell.mk .int 1 := by
    have readback := candidate2_at_run M 16 t.s1 t.s2 t.h2 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [sum, Cell.read_same, truncRem16]
  have nonzero : t.s3.mem "candidate_vne" 0 = Cell.mk .bool Bool.true := by
    have readback := candidate3_at_run M 16 t.s2 t.s3 t.h3 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [remainder, Cell.read_same, truncRem16]
  have sub : t.s4.mem "candidate_vrsub" 0 = Cell.mk .int 15 := by
    have readback := candidate4_at_run M 16 t.s3 t.s4 t.h4 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_4_candidate_vremainder M initial t _]
    simp [remainder, Cell.read_same, truncRem16]
  have limit : t.s5.mem "candidate_vwhere" 0 = Cell.mk .int 15 := by
    have readback := candidate5_at_run M 16 t.s4 t.s5 t.h5 (0 : Fin 16)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_5_candidate_vne M initial t _]
    simp [nonzero, sub, Cell.read_same, truncRem16]
  have flag0 : t.s6.mem "candidate_veq" 0 = Cell.mk .bool Bool.false := by
    have readback := candidate6_at_run M 2048 t.s5 t.s6 t.h6 (0 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_6_candidate_vto_copy M initial t _]
    simp [converted 0 (by decide), Cell.read_same, truncRem16]
  have flag1 : t.s6.mem "candidate_veq" 1 = Cell.mk .bool Bool.true := by
    have readback := candidate6_at_run M 2048 t.s5 t.s6 t.h6 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_6_candidate_vto_copy M initial t _]
    simp [converted 1 (by decide), Cell.read_same, truncRem16]
  have count0 : t.s7.mem "candidate_vto_copy_1" 0 = Cell.mk .int 0 := by
    have readback := candidate7_at_run M 2048 t.s6 t.s7 t.h7 (0 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [flag0, Cell.read_same, truncRem16]
  have count1 : t.s7.mem "candidate_vto_copy_1" 1 = Cell.mk .int 1 := by
    have readback := candidate7_at_run M 2048 t.s6 t.s7 t.h7 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [flag1, Cell.read_same, truncRem16]
  have prefixCount : t.s8.mem "candidate_vcumsum" 1 = Cell.mk .int 1 := by
    have readback := candidate8_at_run M 2048 t.s7 t.s8 t.h8 (1 : Fin 2048)
    refine readback.trans ?_
    have first : Cell.read .int (t.s7.mem "candidate_vto_copy_1" 0)=0 := by simp [count0,Cell.read_same]
    have second : Cell.read .int (t.s7.mem "candidate_vto_copy_1" 1)=1 := by simp [count1,Cell.read_same]
    rw [candidate8_sparse_prefix t.s7 first second 128]
    rfl
  have le : t.s9.mem "candidate_vle" 1 = Cell.mk .bool Bool.true := by
    have readback := candidate9_at_run M 2048 t.s8 t.s9 t.h9 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_9_candidate_vwhere M initial t _]
    simp [prefixCount, limit, Cell.read_same, truncRem16]
  have both : t.s10.mem "candidate_vbitwise_and" 1 = Cell.mk .bool Bool.true := by
    have readback := candidate10_at_run M 2048 t.s9 t.s10 t.h10 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_10_candidate_veq M initial t _]
    simp [flag1, le, Cell.read_same, truncRem16]
  have selected : t.s11.mem "candidate_vwhere_1" 1 = Cell.mk .int 1 := by
    have readback := candidate11_at_run M 2048 t.s10 t.s11 t.h11 (1 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp only [candidate_read_11_candidate_vto_copy M initial t _]
    simp [both, converted 1 (by decide), Cell.read_same, truncRem16]
  have cast : t.s12.mem "candidate_vto_copy_3" 16 = Cell.mk .bf16 (M.cast none .real .bf16 (M.fromInt none 1)) := by
    have readback := candidate12_at_run M 2048 t.s11 t.s12 t.h12 (16 : Fin 2048)
    refine readback.trans ?_
    try simp only [expertIndex,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,Fin.val_zero,Fin.val_ofNat]
    simp [selected, Cell.read_same, truncRem16]
  have readback := candidate13_at_run M 2048 t.s12 t.s13 t.h13 (16 : Fin 2048)
  refine readback.trans ?_
  simpa only [Cell.read_same] using
    congrArg (fun c : Cell α => Cell.mk .bf16 (c.read .bf16)) cast
#axiomsClean candidate_sparse_output

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bool,[2048],"input0"⟩]
  outputs := [⟨.bf16,[2048],"out"⟩]
  scratch := [⟨.int,[2048],"vto_copy"⟩, ⟨.int,[16],"vsum_1"⟩, ⟨.int,[16],"vneg"⟩, ⟨.int,[16],"vremainder"⟩, ⟨.bool,[2048],"veq"⟩, ⟨.int,[2048],"vto_copy_1"⟩, ⟨.int,[2048],"vcumsum"⟩, ⟨.bool,[2048],"vle"⟩, ⟨.bool,[2048],"vbitwise_and"⟩, ⟨.int,[2048],"vwhere"⟩, ⟨.bf16,[2048],"vto_copy_2"⟩, ⟨.int,[2048],"candidate_vto_copy"⟩, ⟨.int,[16],"candidate_vsum_1"⟩, ⟨.int,[16],"candidate_vremainder"⟩, ⟨.bool,[16],"candidate_vne"⟩, ⟨.int,[16],"candidate_vrsub"⟩, ⟨.int,[16],"candidate_vwhere"⟩, ⟨.bool,[2048],"candidate_veq"⟩, ⟨.int,[2048],"candidate_vto_copy_1"⟩, ⟨.int,[2048],"candidate_vcumsum"⟩, ⟨.bool,[2048],"candidate_vle"⟩, ⟨.bool,[2048],"candidate_vbitwise_and"⟩, ⟨.int,[2048],"candidate_vwhere_1"⟩, ⟨.bf16,[2048],"candidate_vto_copy_3"⟩]
  buffers := ["input0", "out", "vto_copy", "vsum_1", "vneg", "vremainder", "veq", "vto_copy_1", "vcumsum", "vle", "vbitwise_and", "vwhere", "vto_copy_2", "candidate_vto_copy", "candidate_vsum_1", "candidate_vremainder", "candidate_vne", "candidate_vrsub", "candidate_vwhere", "candidate_veq", "candidate_vto_copy_1", "candidate_vcumsum", "candidate_vle", "candidate_vbitwise_and", "candidate_vwhere_1", "candidate_vto_copy_3"]
  read := fun _ _ j => TileShape.linearIndex _ j
  inputMask := fun _ _ _ => True
  write := fun _ _ j => TileShape.linearIndex _ j
  outputMask := fun _ _ _ => True
  scratchWrite := fun _ _ j => TileShape.linearIndex _ j
  scratchMask := fun _ _ _ => True
  schedule := fun _ => []
  encode := id
  observe := fun _ _ => id

def pipeline {α : Type} (M : Algebra α) (candidate : Bool)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α) :
    ProgramIO.GuardedProgram (io α) (fun vals => True ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := M,pids := fun _ => 0}]
  outputPrecision := [.bf16]

def witnessVals (α : Type) : (io α).Inputs := by
  intro i
  have hi : i=(0 : Fin 1) := Fin.eq_zero i
  subst i
  exact fun j => decide (j.1.val=0)

def witnessState {α : Type} [Inhabited α] : State α where
  mem := fun region offset => if region="input0" then Cell.mk .bool (decide (offset=0)) else Cell.mk .int 0
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (α : Type) (region : RegionName) : Nat := if region ∈ (io α).buffers then 2048 else 0

theorem witness_in_bounds (α : Type) : (io α).InBounds (witnessBounds α) (witnessVals α) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    change j.1.val * 1 + 0 < 2048
    simpa only [Nat.mul_one, Nat.add_zero] using j.1.isLt
  · intro o j active
    fin_cases o
    change j.1.val * 1 + 0 < 2048
    simpa only [Nat.mul_one, Nat.add_zero] using j.1.isLt
  · intro k j active
    fin_cases k
    all_goals
      have laneFits : j.1.val < 2048 := j.1.isLt.trans_le (by decide)
      change j.1.val * 1 + 0 < 2048
      simpa only [Nat.mul_one, Nat.add_zero] using laneFits

theorem witness_input_cells {α : Type} [Inhabited α] :
    (io α).InputCells (witnessVals α) (witnessState : State α) := by
  intro i j active
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  change TileIndex [2048] at j
  change Cell.mk .bool (decide (j.1.val * 1 + 0 = 0)) = Cell.mk .bool (decide (j.1.val = 0))
  simp

open scoped VeriTile.Spec
/-- A concrete Boolean input distinguishes the full checked-in programs. This
uses only exact integer arithmetic and strict FP32-to-BF16 conversion of 0/1;
it is unrelated to failure of an empirical arithmetic rule. -/
refutation inequivalent (rest : Algebra (FP.Value .fp32)) (domain : FP.Guarded.Domain (FP.Value .fp32))
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline (model rest) Bool.false (fun _ => True) domain ≡[R]
      pipeline (model rest) Bool.true (fun _ => True) domain := by
  intro equivalent
  let M := model rest
  let job : Invocation (FP.Value .fp32) := {kernel := source Bool.false,backend := M,pids := fun _ => 0}
  let seed := job.initial witnessState
  let left := originalTrace M seed
  let right := candidateTrace M seed
  have pattern : ∀ k, k<2048 → Cell.read .bool (seed.mem "input0" k) = decide (k=0) := by
    intro k hk
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have leftRun : runSchedule (pipeline M Bool.false (fun _ => True) domain).jobs witnessState = some left.s11 := by
    simpa [pipeline,source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run M seed left
  have rightRun : runSchedule (pipeline M Bool.true (fun _ => True) domain).jobs witnessState = some right.s13 := by
    simpa [pipeline,source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run M seed right
  have observation := Observation.of_equiv _ _ R equivalent (witnessVals (FP.Value .fp32))
    ⟨trivial,trivial⟩ (witnessBounds _) (witness_in_bounds _) witnessState witness_input_cells
  change Observation.observe (pipeline M Bool.false (fun _ => True) domain) _ witnessState =
    Observation.observe (pipeline M Bool.true (fun _ => True) domain) _ witnessState at observation
  simp only [Observation.observe,leftRun,rightRun,Option.map_some] at observation
  let output : Fin (io (FP.Value .fp32)).outputs.length := ⟨0, by decide⟩
  let index : TileIndex (io (FP.Value .fp32)).outputs[output].shape := ((16 : Fin 2048), PUnit.unit)
  have lane := congrFun (congrFun (Option.some.inj observation) output) index
  have active : (io (FP.Value .fp32)).outputMask output (witnessVals _) index := trivial
  simp only [if_pos active] at lane
  change some (mapCell id (left.s11.mem "out" 16)) = some (mapCell id (right.s13.mem "out" 16)) at lane
  have cells := Option.some.inj lane
  rw [original_sparse_output M seed pattern left,candidate_sparse_output M seed pattern right] at cells
  have values := congrArg (Cell.read .bf16) cells
  simp only [mapCell,mapValue,Cell.read_same,id_eq] at values
  exact converted_distinct rest values

#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_pad_routing_map.SourceGraph
