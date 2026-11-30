import bench.support.FP.PointwiseScratch
namespace VeriTile.Triton.FP.MTPRollForward
open Structural PointwiseScratch DenseRoundtrip
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def model {α : Type} (rest : Algebra α) : Algebra α :=
  { rest with cast := fun p src dst value =>
    if src = .bf16 ∧ dst = .bf16 then value else rest.cast p src dst value }

@[simp] theorem cast_same {α : Type} (rest : Algebra α) (p : Option ComputeDType) (x : α) :
    (model rest).cast p .bf16 .bf16 x = x := by simp [model]

def originalSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vcat_ptr : RegionName := "vcat"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where((r0_z % $(128)) < $(127), tl.load($(input0_ptr) + ((((r0_z / $(128)) % $(2)) * $(128)) + ((((r0_z % $(128)) - $(0)) + $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vcat_ptr) + r0_z, r0_value)
    z = tl.arange($(n))
    value = tl.load($(vcat_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def originalExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (originalSource n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [originalSource, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def candidateSource (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let candidate_vfill_ptr : RegionName := "candidate_vfill"
  let candidate_vselect_scatter_ptr : RegionName := "candidate_vselect_scatter"
  triton {
    r0_z = tl.arange($(2))
    r0_value = tl.cast(0.0, tl.bfloat16)
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(2)])
    tl.store($(candidate_vfill_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(n))
    r1_value = tl.where(((r1_z % $(128)) == $(127)), tl.load($(candidate_vfill_ptr) + ((r1_z / $(128)) % $(2)), dtype=tl.bfloat16), tl.load($(input0_ptr) + ((((r1_z / $(128)) % $(2)) * $(128)) + (((r1_z % $(128)) + $(1)) % $(128))), dtype=tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vselect_scatter_ptr) + r1_z, r1_value)
    z = tl.arange($(n))
    value = tl.load($(candidate_vselect_scatter_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidateExecution {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α) :
    {t : State α // run (model M) (candidateSource n).surfaceBody initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidateSource, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, numericEq, bop,
    store, Region.cast, ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

theorem normalized (n : Nat) (bounded : n ≤ 256) (i : Fin n) :
    i.val / 128 % 2 * 128 + i.val % 128 = i.val := by have hi := i.isLt; omega

theorem same_output {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 256)
    (initial : State α) (i : Fin n) :
    (originalExecution M n initial).val.mem "out" i.val =
      (candidateExecution M n initial).val.mem "out" i.val := by
  simp only [originalExecution,candidateExecution]
  rw [dense_at n "out" _ _ i.val i.isLt, dense_at n "out" _ _ i.val i.isLt]
  simp only [integralMod,normalized n bounded i]
  rw [dense_at n "vcat" _ _ i.val i.isLt, dense_at n "candidate_vselect_scatter" _ _ i.val i.isLt]
  simp only [Cell.read_same,ofFloat,toFloat,cast_same,integralMod]
  have row : i.val / 128 % 2 < 2 := by omega
  rw [dense_at 2 "candidate_vfill" _ _ (i.val / 128 % 2) row]
  simp only [Cell.read_same,ofFloat,toFloat,cast_same,integralMod,Nat.sub_zero]
  by_cases last : i.val % 128 = 127
  · have lt : ¬ i.val % 128 < 127 := by omega
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,last,lt]
  · have lt : i.val % 128 < 127 := by omega
    simp [bop,Broadcast.leftIndex,Broadcast.rightIndex,last,lt]
    rw [dense_other 2 "candidate_vfill" _ _ "input0" _ (by decide)]

theorem original_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (h0 : q ≠ "vcat" ∨ n ≤ offset) (h1 : q ≠ "out" ∨ n ≤ offset) :
    (originalExecution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [originalExecution]
  rw [dense_frame n "out" _ _ q offset h1]
  rw [dense_frame n "vcat" _ _ q offset h0]

theorem original_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounded : n ≤ 256) (bounds : RegionName → Nat) (hx : 256 ≤ bounds "input0")
    (h0 : n ≤ bounds "vcat")
    (h1 : n ≤ bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (originalSource n).surfaceBody initial := by
  simp [originalSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLt, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    evalOp_unfold, State.setReg, numeric, natLt, numericEq, bop, Region.cast, Option.bind,
    Broadcast.leftIndex, Broadcast.rightIndex, integralMod, State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | exact Nat.lt_of_lt_of_le (show 0 < 2 by decide) h0
    | exact Nat.lt_of_lt_of_le (show 1 < 2 by decide) h0
    | omega
    | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hx; have hi := i.isLt; omega)
      | (refine Nat.lt_of_lt_of_le ?_ h0; have hi := i.isLt; omega)
      | (refine Nat.lt_of_lt_of_le ?_ h1; have hi := i.isLt; omega))

theorem candidate_frame {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (initial : State α)
    (q : RegionName) (offset : Nat) (h0 : q ≠ "candidate_vfill" ∨ 2 ≤ offset) (h1 : q ≠ "candidate_vselect_scatter" ∨ n ≤ offset) (h2 : q ≠ "out" ∨ n ≤ offset) :
    (candidateExecution M n initial).val.mem q offset = initial.mem q offset := by
  simp only [candidateExecution]
  rw [dense_frame n "out" _ _ q offset h2]
  rw [dense_frame n "candidate_vselect_scatter" _ _ q offset h1]
  rw [dense_frame 2 "candidate_vfill" _ _ q offset h0]

theorem candidate_safe {α : Type} [Inhabited α] (M : Algebra α) (n : Nat)
    (bounded : n ≤ 256) (bounds : RegionName → Nat) (hx : 256 ≤ bounds "input0")
    (h0 : 2 ≤ bounds "candidate_vfill")
    (h1 : n ≤ bounds "candidate_vselect_scatter")
    (h2 : n ≤ bounds "out") (initial : State α) :
    Safety.traceSafeList (model M) bounds (candidateSource n).surfaceBody initial := by
  simp [candidateSource, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
    Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
    Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
    State.setReg, numeric, natLt, numericEq, bop, store, Region.cast, ComputeDType.eraseDType,
    Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
    evalOp_unfold, State.setReg, numeric, natLt, numericEq, bop, Region.cast, Option.bind,
    Broadcast.leftIndex, Broadcast.rightIndex, integralMod, State.scatter_regs]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | exact Nat.lt_of_lt_of_le (show 0 < 2 by decide) h0
    | exact Nat.lt_of_lt_of_le (show 1 < 2 by decide) h0
    | omega
    | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hx; have hi := i.isLt; omega)
      | (refine Nat.lt_of_lt_of_le ?_ h0; have hi := i.isLt; omega)
      | (refine Nat.lt_of_lt_of_le ?_ h1; have hi := i.isLt; omega)
      | (refine Nat.lt_of_lt_of_le ?_ h2; have hi := i.isLt; omega))

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[256],"input0"⟩]
  outputs := [⟨.bf16,[256],"out"⟩]
  scratch := [⟨.bf16,[256],"vcat"⟩,⟨.bf16,[2],"candidate_vfill"⟩,
    ⟨.bf16,[256],"candidate_vselect_scatter"⟩]
  buffers := ["input0","out","vcat","candidate_vfill","candidate_vselect_scatter"]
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
    ProgramIO.GuardedProgram (io α) allowed domain where
  jobs := [{kernel := if candidate then candidateSource 256 else originalSource 256,
            backend := model M, pids := fun _ => 0}]
  outputPrecision := [.bf16]

open scoped VeriTile.Spec
/-- Same-format BF16 storage preserves the complete shifted-and-padded program
pair, including both safe executions, every output and finite exterior frames. -/
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds bounded initial _
  change (io α).InBounds bounds vals at bounded
  have hx : 256 ≤ bounds "input0" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "input0" := bounded.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hy : 256 ≤ bounds "out" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "out" := bounded.2.2.1 (0 : Fin 1) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have ha : 256 ≤ bounds "vcat" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "vcat" := bounded.2.2.2 (0 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hf : 2 ≤ bounds "candidate_vfill" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [2] (j,PUnit.unit) < bounds "candidate_vfill" := bounded.2.2.2 (1 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hc : 256 ≤ bounds "candidate_vselect_scatter" := bound_of_lanes fun j => by
    have h : TileShape.linearIndex [256] (j,PUnit.unit) < bounds "candidate_vselect_scatter" := bounded.2.2.2 (2 : Fin 3) (j,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  let job : Invocation α := {kernel := originalSource 256, backend := model M, pids := fun _ => 0}
  let seed := job.initial initial
  let left := originalExecution M 256 seed
  let right := candidateExecution M 256 seed
  refine ⟨?_, ?_, left.val, right.val, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact original_safe M 256 (by decide) bounds hx ha hy seed
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact candidate_safe M 256 (by decide) bounds hx hf hc hy seed
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, runSchedule_singleton, Invocation.run, Structural.exec] using left.property
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, runSchedule_singleton, Invocation.run, Structural.exec] using right.property
  · intro o j _
    have ho : o = (0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.val.mem "out" (TileShape.linearIndex [256] j)) =
      mapCell id (right.val.mem "out" (TileShape.linearIndex [256] j))
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
      congrArg (mapCell id) (same_output M 256 (by decide) seed j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 256) q "vcat" offset fun j => by
      have h : q ≠ "vcat" ∨ offset ≠ TileShape.linearIndex [256] (j,PUnit.unit) := outside.2 (0 : Fin 3) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 256) q "out" offset fun j => by
      have h : q ≠ "out" ∨ offset ≠ TileShape.linearIndex [256] (j,PUnit.unit) := outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    exact (original_frame M 256 seed q offset o0 o1).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have o0 := outside_of_lanes (n := 2) q "candidate_vfill" offset fun j => by
      have h : q ≠ "candidate_vfill" ∨ offset ≠ TileShape.linearIndex [2] (j,PUnit.unit) := outside.2 (1 : Fin 3) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 256) q "candidate_vselect_scatter" offset fun j => by
      have h : q ≠ "candidate_vselect_scatter" ∨ offset ≠ TileShape.linearIndex [256] (j,PUnit.unit) := outside.2 (2 : Fin 3) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 256) q "out" offset fun j => by
      have h : q ≠ "out" ∨ offset ≠ TileShape.linearIndex [256] (j,PUnit.unit) := outside.1 (0 : Fin 1) (j,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    exact (candidate_frame M 256 seed q offset o0 o1 o2).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)

#axiomsClean same_output
#axiomsClean original_safe
#axiomsClean candidate_safe
#axiomsClean equivalent
#print_fp_assumptions equivalent
end
end VeriTile.Triton.FP.MTPRollForward
