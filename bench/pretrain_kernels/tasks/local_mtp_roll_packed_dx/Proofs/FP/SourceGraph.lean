import bench.pretrain_kernels.tasks.local_mtp_roll_packed_dx.IO
import bench.support.FP.PointwiseScratch
import VeriTile.Triton.Float.PrecisionIdentityLaws
import VeriTile.Meta.Disprove
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.GuardedProgramIO


namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

abbrev Carrier := FP.PrecisionIdentityLaws.CastValue
abbrev zero16 := FP.Value.zero .bf16
abbrev negZero16 := FP.Value.zero .bf16 Bool.true
abbrev zero32 := FP.Value.zero .fp32

def model (rest : Algebra Carrier) : Algebra Carrier := by
  classical
  exact {rest with
    literal := fun p dtype value =>
      if value=0 then if dtype=.bf16 then .inl zero16 else .inr zero32
      else rest.literal p dtype value
    cast := fun p src dst value =>
      if src=dst then value else match src,dst,value with
      | .bf16,.fp32,.inl x | .bf16,.real,.inl x => .inr (FP.cast .fp32 .ieeeValue x)
      | .fp32,.bf16,.inr x | .real,.bf16,.inr x => .inl (FP.cast .bf16 .ieeeValue x)
      | _,_,_ => rest.cast p src dst value
    binary := fun p dtype operation left right =>
      match dtype,operation,left,right with
      | .bf16,.add,.inl x,.inl y => .inl (FP.add .ieeeValue x y)
      | _,_,_,_ => rest.binary p dtype operation left right }

@[simp] theorem cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (x : Carrier) :
    (model rest).cast p .bf16 .bf16 x = x := by simp [model]
@[simp] theorem zero_cast (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).cast p .real .bf16 ((model rest).literal p .real 0) = .inl zero16 := by
  simp only [model,ite_true]
  have h : FP.cast .bf16 .ieeeValue zero32 = zero16 := by decide +kernel
  simp [h]
@[simp] theorem add_zero_neg (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).binary p .bf16 .add (.inl zero16) (.inl negZero16) = .inl zero16 := by
  change Sum.inl (FP.add .ieeeValue zero16 negZero16) = Sum.inl zero16
  congr 1
  decide +kernel



@[simp] theorem add_neg_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).binary p .bf16 .add (.inl negZero16) (.inl zero16) = .inl zero16 := by
  change Sum.inl (FP.add .ieeeValue negZero16 zero16) = Sum.inl zero16
  congr 1
  decide +kernel
@[simp] theorem add_zero_zero (rest : Algebra Carrier) (p : Option ComputeDType) :
    (model rest).binary p .bf16 .add (.inl zero16) (.inl zero16) = .inl zero16 := by
  change Sum.inl (FP.add .ieeeValue zero16 zero16) = Sum.inl zero16
  congr 1
  decide +kernel

def originalSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  let vadd_ptr : RegionName := "vadd"
  let vslice_backward_4_ptr : RegionName := "vslice_backward_4"
  let vslice_backward_5_ptr : RegionName := "vslice_backward_5"
  let vadd_1_ptr : RegionName := "vadd_1"
  let vslice_backward_6_ptr : RegionName := "vslice_backward_6"
  let vslice_backward_7_ptr : RegionName := "vslice_backward_7"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r0_z = tl.arange($(96))
    r0_value = tl.where((((r0_z % $(48)) >= $(1)) & ((r0_z % $(48)) < $(48)) & (((r0_z % $(48)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r0_z / $(48)) % $(2)) * $(128)) + ((((r0_z % $(48)) - $(1)) + $(80)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(96)])
    tl.store($(vslice_backward_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(256))
    r1_value = tl.where((((r1_z % $(128)) >= $(80)) & ((r1_z % $(128)) < $(128)) & (((r1_z % $(128)) - $(80)) % $(1) == $(0))), tl.load($(vslice_backward_ptr) + ((((r1_z / $(128)) % $(2)) * $(48)) + (((r1_z % $(128)) - $(80)) % $(48))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(256)])
    tl.store($(vslice_backward_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(64))
    r2_value = tl.where((((r2_z % $(32)) >= $(1)) & ((r2_z % $(32)) < $(32)) & (((r2_z % $(32)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r2_z / $(32)) % $(2)) * $(128)) + ((((r2_z % $(32)) - $(1)) + $(48)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(64)])
    tl.store($(vslice_backward_2_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(256))
    r3_value = tl.where((((r3_z % $(128)) >= $(48)) & ((r3_z % $(128)) < $(80)) & (((r3_z % $(128)) - $(48)) % $(1) == $(0))), tl.load($(vslice_backward_2_ptr) + ((((r3_z / $(128)) % $(2)) * $(32)) + (((r3_z % $(128)) - $(48)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(256)])
    tl.store($(vslice_backward_3_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(256))
    r4_value = (tl.load($(vslice_backward_1_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(256)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(64))
    r5_value = tl.where((((r5_z % $(32)) >= $(1)) & ((r5_z % $(32)) < $(32)) & (((r5_z % $(32)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r5_z / $(32)) % $(2)) * $(128)) + ((((r5_z % $(32)) - $(1)) + $(16)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(64)])
    tl.store($(vslice_backward_4_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(256))
    r6_value = tl.where((((r6_z % $(128)) >= $(16)) & ((r6_z % $(128)) < $(48)) & (((r6_z % $(128)) - $(16)) % $(1) == $(0))), tl.load($(vslice_backward_4_ptr) + ((((r6_z / $(128)) % $(2)) * $(32)) + (((r6_z % $(128)) - $(16)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(256)])
    tl.store($(vslice_backward_5_ptr) + r6_z, r6_value)
    r7_z = tl.arange($(256))
    r7_value = (tl.load($(vadd_ptr) + ((((r7_z / $(128)) % $(2)) * $(128)) + (r7_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_5_ptr) + ((((r7_z / $(128)) % $(2)) * $(128)) + (r7_z % $(128))), dtype=tl.bfloat16))
    r7_value = r7_value.to(tl.bfloat16)
    r7_value = tl.broadcast_to(r7_value, [$(256)])
    tl.store($(vadd_1_ptr) + r7_z, r7_value)
    r8_z = tl.arange($(32))
    r8_value = tl.where((((r8_z % $(16)) >= $(1)) & ((r8_z % $(16)) < $(16)) & (((r8_z % $(16)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r8_z / $(16)) % $(2)) * $(128)) + (((r8_z % $(16)) - $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r8_value = r8_value.to(tl.bfloat16)
    r8_value = tl.broadcast_to(r8_value, [$(32)])
    tl.store($(vslice_backward_6_ptr) + r8_z, r8_value)
    r9_z = tl.arange($(256))
    r9_value = tl.where((((r9_z % $(128)) >= $(0)) & ((r9_z % $(128)) < $(16)) & (((r9_z % $(128)) - $(0)) % $(1) == $(0))), tl.load($(vslice_backward_6_ptr) + ((((r9_z / $(128)) % $(2)) * $(16)) + (((r9_z % $(128)) - $(0)) % $(16))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(256)])
    tl.store($(vslice_backward_7_ptr) + r9_z, r9_value)
    r10_z = tl.arange($(256))
    r10_value = (tl.load($(vadd_1_ptr) + ((((r10_z / $(128)) % $(2)) * $(128)) + (r10_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_7_ptr) + ((((r10_z / $(128)) % $(2)) * $(128)) + (r10_z % $(128))), dtype=tl.bfloat16))
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(256)])
    tl.store($(vadd_2_ptr) + r10_z, r10_value)
    z = tl.arange($(256))
    value = tl.load($(vadd_2_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(256)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vslice_backward_ptr : RegionName := "vslice_backward"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.where((((r0_z % $(48)) >= $(1)) & ((r0_z % $(48)) < $(48)) & (((r0_z % $(48)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r0_z / $(48)) % $(2)) * $(128)) + ((((r0_z % $(48)) - $(1)) + $(80)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r0_value = r0_value.to(tl.bfloat16)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vslice_backward_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let vslice_backward_ptr : RegionName := "vslice_backward"
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.where((((r1_z % $(128)) >= $(80)) & ((r1_z % $(128)) < $(128)) & (((r1_z % $(128)) - $(80)) % $(1) == $(0))), tl.load($(vslice_backward_ptr) + ((((r1_z / $(128)) % $(2)) * $(48)) + (((r1_z % $(128)) - $(80)) % $(48))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vslice_backward_1_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original1Execution

def original2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.where((((r2_z % $(32)) >= $(1)) & ((r2_z % $(32)) < $(32)) & (((r2_z % $(32)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r2_z / $(32)) % $(2)) * $(128)) + ((((r2_z % $(32)) - $(1)) + $(48)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vslice_backward_2_ptr) + r2_z, r2_value)
  }

def original2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let vslice_backward_2_ptr : RegionName := "vslice_backward_2"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.where((((r3_z % $(128)) >= $(48)) & ((r3_z % $(128)) < $(80)) & (((r3_z % $(128)) - $(48)) % $(1) == $(0))), tl.load($(vslice_backward_2_ptr) + ((((r3_z / $(128)) % $(2)) * $(32)) + (((r3_z % $(128)) - $(48)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r3_value = r3_value.to(tl.bfloat16)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vslice_backward_3_ptr) + r3_z, r3_value)
  }

def original3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let vslice_backward_1_ptr : RegionName := "vslice_backward_1"
  let vslice_backward_3_ptr : RegionName := "vslice_backward_3"
  let vadd_ptr : RegionName := "vadd"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(vslice_backward_1_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_3_ptr) + ((((r4_z / $(128)) % $(2)) * $(128)) + (r4_z % $(128))), dtype=tl.bfloat16))
    r4_value = r4_value.to(tl.bfloat16)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vadd_ptr) + r4_z, r4_value)
  }

def original4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original4 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vslice_backward_4_ptr : RegionName := "vslice_backward_4"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.where((((r5_z % $(32)) >= $(1)) & ((r5_z % $(32)) < $(32)) & (((r5_z % $(32)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r5_z / $(32)) % $(2)) * $(128)) + ((((r5_z % $(32)) - $(1)) + $(16)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r5_value = r5_value.to(tl.bfloat16)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vslice_backward_4_ptr) + r5_z, r5_value)
  }

def original5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original5 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original5Execution

def original6 (n : Nat) : ComputeKernel :=
  let vslice_backward_4_ptr : RegionName := "vslice_backward_4"
  let vslice_backward_5_ptr : RegionName := "vslice_backward_5"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.where((((r6_z % $(128)) >= $(16)) & ((r6_z % $(128)) < $(48)) & (((r6_z % $(128)) - $(16)) % $(1) == $(0))), tl.load($(vslice_backward_4_ptr) + ((((r6_z / $(128)) % $(2)) * $(32)) + (((r6_z % $(128)) - $(16)) % $(32))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r6_value = r6_value.to(tl.bfloat16)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vslice_backward_5_ptr) + r6_z, r6_value)
  }

def original6Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original6 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original6Execution

def original7 (n : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := "vadd"
  let vslice_backward_5_ptr : RegionName := "vslice_backward_5"
  let vadd_1_ptr : RegionName := "vadd_1"
  triton {
    r7_z = tl.arange($(n))
    r7_value = (tl.load($(vadd_ptr) + ((((r7_z / $(128)) % $(2)) * $(128)) + (r7_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_5_ptr) + ((((r7_z / $(128)) % $(2)) * $(128)) + (r7_z % $(128))), dtype=tl.bfloat16))
    r7_value = r7_value.to(tl.bfloat16)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vadd_1_ptr) + r7_z, r7_value)
  }

def original7Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original7 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original7Execution

def original8 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vslice_backward_6_ptr : RegionName := "vslice_backward_6"
  triton {
    r8_z = tl.arange($(n))
    r8_value = tl.where((((r8_z % $(16)) >= $(1)) & ((r8_z % $(16)) < $(16)) & (((r8_z % $(16)) - $(1)) % $(1) == $(0))), tl.load($(input0_ptr) + ((((r8_z / $(16)) % $(2)) * $(128)) + (((r8_z % $(16)) - $(1)) % $(128))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r8_value = r8_value.to(tl.bfloat16)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vslice_backward_6_ptr) + r8_z, r8_value)
  }

def original8Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original8 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original8,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original8Execution

def original9 (n : Nat) : ComputeKernel :=
  let vslice_backward_6_ptr : RegionName := "vslice_backward_6"
  let vslice_backward_7_ptr : RegionName := "vslice_backward_7"
  triton {
    r9_z = tl.arange($(n))
    r9_value = tl.where((((r9_z % $(128)) >= $(0)) & ((r9_z % $(128)) < $(16)) & (((r9_z % $(128)) - $(0)) % $(1) == $(0))), tl.load($(vslice_backward_6_ptr) + ((((r9_z / $(128)) % $(2)) * $(16)) + (((r9_z % $(128)) - $(0)) % $(16))), dtype=tl.bfloat16), tl.cast(0.0, tl.bfloat16))
    r9_value = r9_value.to(tl.bfloat16)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vslice_backward_7_ptr) + r9_z, r9_value)
  }

def original9Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original9 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original9,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original9Execution

def original10 (n : Nat) : ComputeKernel :=
  let vadd_1_ptr : RegionName := "vadd_1"
  let vslice_backward_7_ptr : RegionName := "vslice_backward_7"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    r10_z = tl.arange($(n))
    r10_value = (tl.load($(vadd_1_ptr) + ((((r10_z / $(128)) % $(2)) * $(128)) + (r10_z % $(128))), dtype=tl.bfloat16) + tl.load($(vslice_backward_7_ptr) + ((((r10_z / $(128)) % $(2)) * $(128)) + (r10_z % $(128))), dtype=tl.bfloat16))
    r10_value = r10_value.to(tl.bfloat16)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vadd_2_ptr) + r10_z, r10_value)
  }

def original10Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original10 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original10,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original10Execution

def original11 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vadd_2_ptr : RegionName := "vadd_2"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vadd_2_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original11Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original11 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original11,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean original11Execution

theorem original_stages : originalSource.surfaceBody =
    (original0 96).surfaceBody ++ ((original1 256).surfaceBody ++ ((original2 64).surfaceBody ++ ((original3 256).surfaceBody ++ ((original4 256).surfaceBody ++ ((original5 64).surfaceBody ++ ((original6 256).surfaceBody ++ ((original7 256).surfaceBody ++ ((original8 32).surfaceBody ++ ((original9 256).surfaceBody ++ ((original10 256).surfaceBody ++ ((original11 256).surfaceBody))))))))))) := by rfl

def candidateSource : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let out_ptr : RegionName := "out"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_1_ptr : RegionName := "candidate_vindex_fill_1"
  triton {
    r0_z = tl.arange($(4))
    r0_value = (tl.load($(constant53d3e3c65e_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(4)])
    tl.store($(candidate_vsub_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(4))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(4)])
    tl.store($(candidate_vremainder_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(256))
    r2_value = tl.broadcast_to(tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(2)) * $(128)) + (r2_z % $(128))), dtype=tl.bfloat16), [$(256)])
    for r2_lane in range($(4)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(4)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(256)])
    tl.store($(candidate_vindex_fill_1_ptr) + r2_z, r2_value)
    z = tl.arange($(256))
    value = tl.load($(candidate_vindex_fill_1_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (((z % $(128)) + $(127)) % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(256)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let constant53d3e3c65e_ptr : RegionName := "constant53d3e3c65e"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(constant53d3e3c65e_ptr) + (r0_z + $(1)), dtype=tl.int64) - tl.full([], $(1), dtype=tl.int64))
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vsub_ptr) + r0_z, r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate0Execution

def candidate1 (n : Nat) : ComputeKernel :=
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  triton {
    r1_z = tl.arange($(n))
    r1_value = (tl.load($(candidate_vsub_ptr) + r1_z, dtype=tl.int64) % tl.full([], $(128), dtype=tl.int64))
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vremainder_ptr) + r1_z, r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate1Execution

def candidate2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vremainder_ptr : RegionName := "candidate_vremainder"
  let candidate_vindex_fill_1_ptr : RegionName := "candidate_vindex_fill_1"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.broadcast_to(tl.load($(input0_ptr) + ((((r2_z / $(128)) % $(2)) * $(128)) + (r2_z % $(128))), dtype=tl.bfloat16), [$(n)])
    for r2_lane in range($(4)) {
      r2_value = tl.where(tl.load($(candidate_vremainder_ptr) + (r2_lane % $(4)), dtype=tl.int64) == tl.cast((r2_z % $(128)), tl.int64), tl.cast(0.0, tl.bfloat16), r2_value)
    }
    r2_value = r2_value.to(tl.bfloat16)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vindex_fill_1_ptr) + r2_z, r2_value)
  }

def candidate3 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vindex_fill_1_ptr : RegionName := "candidate_vindex_fill_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vindex_fill_1_ptr) + ((((z / $(128)) % $(2)) * $(128)) + (((z % $(128)) + $(127)) % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,IntegerExpr.sameShape,natLt,natLe,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs]
  rfl
#axiomsClean candidate3Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 4).surfaceBody ++ ((candidate1 4).surfaceBody ++ ((candidate2 256).surfaceBody ++ ((candidate3 256).surfaceBody))) := by rfl

#axiomsClean original_stages
#axiomsClean candidate_stages
#axiomsClean add_neg_zero
#axiomsClean add_zero_zero
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original1_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original1Execution rest n initial).val.mem "vslice_backward_1" 1 = Cell.mk .bf16 (.inl zero16) := by
  simp only [original1Execution]
  rw [dense_at n "vslice_backward_1" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original1_at_one

theorem original3_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original3Execution rest n initial).val.mem "vslice_backward_3" 1 = Cell.mk .bf16 (.inl zero16) := by
  simp only [original3Execution]
  rw [dense_at n "vslice_backward_3" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original3_at_one

theorem original4_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original4Execution rest n initial).val.mem "vadd" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vslice_backward_1" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_3" 1)))) := by
  simp only [original4Execution]
  rw [dense_at n "vadd" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original4_at_one

theorem original6_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original6Execution rest n initial).val.mem "vslice_backward_5" 1 = Cell.mk .bf16 (.inl zero16) := by
  simp only [original6Execution]
  rw [dense_at n "vslice_backward_5" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original6_at_one

theorem original7_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original7Execution rest n initial).val.mem "vadd_1" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vadd" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_5" 1)))) := by
  simp only [original7Execution]
  rw [dense_at n "vadd_1" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original7_at_one

theorem original8_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original8Execution rest n initial).val.mem "vslice_backward_6" 1 = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "input0" 0)) := by
  simp only [original8Execution]
  rw [dense_at n "vslice_backward_6" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original8_at_one

theorem original9_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original9Execution rest n initial).val.mem "vslice_backward_7" 1 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vslice_backward_6" 1))) := by
  simp only [original9Execution]
  rw [dense_at n "vslice_backward_7" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original9_at_one

theorem original10_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original10Execution rest n initial).val.mem "vadd_2" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vadd_1" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_7" 1)))) := by
  simp only [original10Execution]
  rw [dense_at n "vadd_2" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original10_at_one

theorem original11_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (original11Execution rest n initial).val.mem "out" 1 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd_2" 1))) := by
  simp only [original11Execution]
  rw [dense_at n "out" _ _ 1 positive]
  simp only [ofFloat,toFloat,Cell.read_same,cast_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num [zero_cast]
#axiomsClean original11_at_one

def truncRem128 (a : Int) : Int := a - if a<0 then -(128*((-a)/128)) else 128*(a/128)

theorem candidate0_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate0Execution rest n initial).val.mem "candidate_vsub" i.val =
      Cell.mk .int (Cell.read .int (initial.mem "constant53d3e3c65e" (i.val+1))-1) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vsub" _ _ i.val i.isLt]
  try simp only [ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try rfl

theorem candidate1_at (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (candidate1Execution rest n initial).val.mem "candidate_vremainder" i.val =
      Cell.mk .int (truncRem128 (Cell.read .int (initial.mem "candidate_vsub" i.val))) := by
  simp only [candidate1Execution]
  rw [dense_at n "candidate_vremainder" _ _ i.val i.isLt]
  simp [ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,IntegerExpr.sameShape,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,truncRem128]

theorem candidate3_at_one (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial : State Carrier) :
    (candidate3Execution rest n initial).val.mem "out" 1 =
      Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vindex_fill_1" 0)) := by
  simp only [candidate3Execution]
  rw [dense_at n "out" _ _ 1 positive]
  try simp only [ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,
    numericLt,numericLe,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex]
  try norm_num

#axiomsClean candidate0_at
#axiomsClean candidate1_at
#axiomsClean candidate3_at_one
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.FillLoop
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
def setup (n : Nat) := (candidate2 n).surfaceBody.take 2
def body (n : Nat) := match (candidate2 n).surfaceBody[2]? with
  | some (.forRangeDyn _ _ _ _ code) => code
  | _ => []
def tail (n : Nat) := (candidate2 n).surfaceBody.drop 3

theorem decomposition (n : Nat) : (candidate2 n).surfaceBody =
    setup n ++ ([.forRangeDyn "r2_lane" (.constNat 0) (.constNat 4) (.constNat 1) (body n)] ++ tail n) := by rfl

def setupExecution (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {t : State Carrier // run (model M) (setup n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [setup,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind]
  try rfl

def bodyExecution (M : Algebra Carrier) (n lane : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    {t : State Carrier // run (model M) (body n)
      (initial.setReg "r2_lane" .nat [] (fun _ => lane)) = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [body,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,hz,hv]
  try rfl

def zeroValue (M : Algebra Carrier) : Carrier := (model M).cast none .real .bf16 ((model M).literal none .real 0.0)
def initialValues (n : Nat) (initial : State Carrier) : Values Carrier .bf16 [n] :=
  fun i => Cell.read .bf16 (initial.mem "input0" ((i.1.val/128%2)*128+i.1.val%128))
def nextValues (M : Algebra Carrier) (n lane : Nat)
    (initial : State Carrier) (values : Values Carrier .bf16 [n]) : Values Carrier .bf16 [n] :=
  fun i => if Cell.read .int (initial.mem "candidate_vremainder" (lane%4)) = Int.ofNat (i.1.val%128)
    then zeroValue M else values i

theorem setup_z (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    (setupExecution M n initial).val.regs .nat [n] "r2_z" = some (fun i => i.1.val) := by
  simp [setupExecution,State.setReg]

theorem setup_value (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    (setupExecution M n initial).val.regs .bf16 [n] "r2_value" = some (initialValues n initial)  := by
  simp only [setupExecution,State.setReg]
  unfold initialValues
  rfl

theorem setup_mem (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    (setupExecution M n initial).val.mem = initial.mem := by rfl

theorem body_z (M : Algebra Carrier) (n lane : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .nat [n] "r2_z" = some (fun i => i.1.val) := by
  simp [bodyExecution,State.setReg,hz]
theorem body_value (M : Algebra Carrier) (n lane : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.regs .bf16 [n] "r2_value" =
      some (nextValues M n lane initial values) := by
  simp [bodyExecution,State.setReg,nextValues,zeroValue,cast_same,
    integralMod,numeric,numericEq,bop,Broadcast.leftIndex,Broadcast.rightIndex,ofFloat,toFloat,Int.natCast_emod]
  try rfl
theorem body_mem (M : Algebra Carrier) (n lane : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    (bodyExecution M n lane initial values hz hv).val.mem = initial.mem := by rfl

def tailExecution (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    {t : State Carrier // run (model M) (tail n) initial = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [tail,candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  try rfl

theorem tail_at (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) (i : Fin n) :
    (tailExecution M n initial values hz hv).val.mem "candidate_vindex_fill_1" i.val =
      Cell.mk .bf16 (values (i,PUnit.unit)) := by
  simp only [tailExecution]
  rw [dense_at n "candidate_vindex_fill_1" _ _ i.val i.isLt]
  simp only [Cell.read_same,ofFloat,toFloat,cast_same]
  try rfl


def expected (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (count : Nat) : Values Carrier .bf16 [n] :=
  (List.range count).foldl (fun values lane => nextValues M n lane initial values) (initialValues n initial)

theorem expected_succ (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (count : Nat) :
    expected M n initial (count+1) = nextValues M n count initial (expected M n initial count) := by
  simp [expected,List.range_succ,List.foldl_append]

structure FillState (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (count : Nat) where
  state : State Carrier
  z : state.regs .nat [n] "r2_z" = some (fun i => i.1.val)
  value : state.regs .bf16 [n] "r2_value" = some (expected M n initial count)
  mem : state.mem = initial.mem

def setupState (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {t : FillState M n initial 0 // run (model M) (setup n) initial = some t.state} := by
  let t := setupExecution M n initial
  refine ⟨⟨t.val,setup_z M n initial,?_,setup_mem M n initial⟩,t.property⟩
  simpa only [expected,List.range_zero,List.foldl_nil] using setup_value M n initial

def stepState (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (count : Nat) (current : FillState M n initial count) :
    {t : FillState M n initial (count+1) // run (model M) (body n)
      (current.state.setReg "r2_lane" .nat [] (fun _ => count)) = some t.state} := by
  let t := bodyExecution M n count current.state (expected M n initial count) current.z current.value
  refine ⟨⟨t.val,body_z M n count current.state _ current.z current.value,?_,
    (body_mem M n count current.state _ current.z current.value).trans current.mem⟩,t.property⟩
  have h := body_value M n count current.state (expected M n initial count) current.z current.value
  rw [expected_succ]
  change t.val.regs .bf16 [n] "r2_value" = _
  rw [h]
  congr 1
  unfold nextValues
  rw [current.mem]

structure Trace (M : Algebra Carrier) (n : Nat) (initial : State Carrier) where
  t0 : FillState M n initial 0
  t1 : FillState M n initial 1
  t2 : FillState M n initial 2
  t3 : FillState M n initial 3
  t4 : FillState M n initial 4
  final : State Carrier
  h0 : run (model M) (setup n) initial = some t0.state
  h1 : run (model M) (body n) (t0.state.setReg "r2_lane" .nat [] (fun _ => 0)) = some t1.state
  h2 : run (model M) (body n) (t1.state.setReg "r2_lane" .nat [] (fun _ => 1)) = some t2.state
  h3 : run (model M) (body n) (t2.state.setReg "r2_lane" .nat [] (fun _ => 2)) = some t3.state
  h4 : run (model M) (body n) (t3.state.setReg "r2_lane" .nat [] (fun _ => 3)) = some t4.state
  ht : run (model M) (tail n) t4.state = some final

def trace (M : Algebra Carrier) (n : Nat) (initial : State Carrier) : Trace M n initial := by
  obtain ⟨t0,h0⟩ := setupState M n initial
  obtain ⟨t1,h1⟩ := stepState M n initial 0 t0
  obtain ⟨t2,h2⟩ := stepState M n initial 1 t1
  obtain ⟨t3,h3⟩ := stepState M n initial 2 t2
  obtain ⟨t4,h4⟩ := stepState M n initial 3 t3
  obtain ⟨final,ht⟩ := tailExecution M n t4.state (expected M n initial 4) t4.z t4.value
  exact ⟨t0,t1,t2,t3,t4,final,h0,h1,h2,h3,h4,ht⟩

theorem trace_run (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (t : Trace M n initial) :
    run (model M) (candidate2 n).surfaceBody initial = some t.final := by
  rw [decomposition,run_append,t.h0]
  simp only [Option.bind_some,List.cons_append,List.nil_append,run,step,evalOp_unfold]
  change ((range (model M) "r2_lane" 0 4 1 (body n) t.t0.state) >>= fun z => run (model M) (tail n) z) = some t.final
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h1]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h2]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h3]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
  rw [t.h4]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,Option.bind_some]
  exact t.ht


theorem tail_frame (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill_1" ∨ n≤offset) :
    (tailExecution M n initial values hz hv).val.mem q offset = initial.mem q offset := by
  simp only [tailExecution]
  exact dense_frame n "candidate_vindex_fill_1" _ _ q offset outside

theorem trace_at (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (t : Trace M n initial) (i : Fin n) :
    t.final.mem "candidate_vindex_fill_1" i.val = Cell.mk .bf16 (expected M n initial 4 (i,PUnit.unit)) := by
  have eq : t.final = (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).property)
  rw [eq]
  exact tail_at M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value i

theorem trace_frame (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (t : Trace M n initial) (q : RegionName) (offset : Nat)
    (outside : q≠"candidate_vindex_fill_1" ∨ n≤offset) :
    t.final.mem q offset = initial.mem q offset := by
  have eq : t.final = (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).val :=
    Option.some.inj (t.ht.symm.trans (tailExecution M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value).property)
  rw [eq,tail_frame M n t.t4.state (expected M n initial 4) t.t4.z t.t4.value q offset outside]
  exact congrFun (congrFun t.t4.mem q) offset

def execution (M : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {t : State Carrier // run (model M) (candidate2 n).surfaceBody initial = some t} :=
  ⟨(trace M n initial).final,trace_run M n initial (trace M n initial)⟩

theorem execution_at (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (i : Fin n) :
    (execution M n initial).val.mem "candidate_vindex_fill_1" i.val =
      Cell.mk .bf16 (expected M n initial 4 (i,PUnit.unit)) :=
  trace_at M n initial (trace M n initial) i

theorem execution_frame (M : Algebra Carrier) (n : Nat) (initial : State Carrier)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill_1" ∨ n≤offset) :
    (execution M n initial).val.mem q offset = initial.mem q offset :=
  trace_frame M n initial (trace M n initial) q offset outside

#axiomsClean trace_run
#axiomsClean execution_at
#axiomsClean execution_frame
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.FillLoop

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

abbrev candidate2Execution := FillLoop.execution

structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  s6 : State Carrier
  s7 : State Carrier
  s8 : State Carrier
  s9 : State Carrier
  s10 : State Carrier
  s11 : State Carrier
  h0 : run (model rest) (original0 96).surfaceBody initial = some s0
  h1 : run (model rest) (original1 256).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 64).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 256).surfaceBody s2 = some s3
  h4 : run (model rest) (original4 256).surfaceBody s3 = some s4
  h5 : run (model rest) (original5 64).surfaceBody s4 = some s5
  h6 : run (model rest) (original6 256).surfaceBody s5 = some s6
  h7 : run (model rest) (original7 256).surfaceBody s6 = some s7
  h8 : run (model rest) (original8 32).surfaceBody s7 = some s8
  h9 : run (model rest) (original9 256).surfaceBody s8 = some s9
  h10 : run (model rest) (original10 256).surfaceBody s9 = some s10
  h11 : run (model rest) (original11 256).surfaceBody s10 = some s11

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 96 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 256 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 64 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 256 s2
  obtain ⟨s4,h4⟩ := original4Execution rest 256 s3
  obtain ⟨s5,h5⟩ := original5Execution rest 64 s4
  obtain ⟨s6,h6⟩ := original6Execution rest 256 s5
  obtain ⟨s7,h7⟩ := original7Execution rest 256 s6
  obtain ⟨s8,h8⟩ := original8Execution rest 32 s7
  obtain ⟨s9,h9⟩ := original9Execution rest 256 s8
  obtain ⟨s10,h10⟩ := original10Execution rest 256 s9
  obtain ⟨s11,h11⟩ := original11Execution rest 256 s10
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) : run (model rest) originalSource.surfaceBody initial = some t.s11 := by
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

theorem original0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame n "vslice_backward" _ _ q offset outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vslice_backward_1" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_2" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame n "vslice_backward_2" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_3" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "vslice_backward_3" _ _ q offset outside
#axiomsClean original3_frame_run

theorem original4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vadd" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  simp only [original4Execution]
  exact dense_frame n "vadd" _ _ q offset outside
#axiomsClean original4_frame_run

theorem original5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_4" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame n "vslice_backward_4" _ _ q offset outside
#axiomsClean original5_frame_run

theorem original6_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_5" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  simp only [original6Execution]
  exact dense_frame n "vslice_backward_5" _ _ q offset outside
#axiomsClean original6_frame_run

theorem original7_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original7 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vadd_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest n initial).property)
  rw [same]
  simp only [original7Execution]
  exact dense_frame n "vadd_1" _ _ q offset outside
#axiomsClean original7_frame_run

theorem original8_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original8 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_6" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original8Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original8Execution rest n initial).property)
  rw [same]
  simp only [original8Execution]
  exact dense_frame n "vslice_backward_6" _ _ q offset outside
#axiomsClean original8_frame_run

theorem original9_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original9 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vslice_backward_7" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original9Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original9Execution rest n initial).property)
  rw [same]
  simp only [original9Execution]
  exact dense_frame n "vslice_backward_7" _ _ q offset outside
#axiomsClean original9_frame_run

theorem original10_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original10 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vadd_2" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original10Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original10Execution rest n initial).property)
  rw [same]
  simp only [original10Execution]
  exact dense_frame n "vadd_2" _ _ q offset outside
#axiomsClean original10_frame_run

theorem original11_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original11 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original11Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original11Execution rest n initial).property)
  rw [same]
  simp only [original11Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean original11_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  h0 : run (model rest) (candidate0 4).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 4).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 256).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 256).surfaceBody s2 = some s3

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 4 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 4 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 256 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 256 s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) : run (model rest) candidateSource.surfaceBody initial = some t.s3 := by
  rw [candidate_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

theorem candidate0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact dense_frame n "candidate_vsub" _ _ q offset outside
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vremainder" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact dense_frame n "candidate_vremainder" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vindex_fill_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  exact FillLoop.execution_frame rest n initial q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean candidate3_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original1_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final) :
    final.mem "vslice_backward_1" 1 = Cell.mk .bf16 (.inl zero16) := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  exact original1_at_one rest n positive initial

theorem original3_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final) :
    final.mem "vslice_backward_3" 1 = Cell.mk .bf16 (.inl zero16) := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at_one rest n positive initial

theorem original4_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final) :
    final.mem "vadd" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vslice_backward_1" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_3" 1)))) := by
  have same : final = (original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  exact original4_at_one rest n positive initial

theorem original6_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original6 n).surfaceBody initial = some final) :
    final.mem "vslice_backward_5" 1 = Cell.mk .bf16 (.inl zero16) := by
  have same : final = (original6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original6Execution rest n initial).property)
  rw [same]
  exact original6_at_one rest n positive initial

theorem original7_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original7 n).surfaceBody initial = some final) :
    final.mem "vadd_1" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vadd" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_5" 1)))) := by
  have same : final = (original7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original7Execution rest n initial).property)
  rw [same]
  exact original7_at_one rest n positive initial

theorem original8_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original8 n).surfaceBody initial = some final) :
    final.mem "vslice_backward_6" 1 = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "input0" 0)) := by
  have same : final = (original8Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original8Execution rest n initial).property)
  rw [same]
  exact original8_at_one rest n positive initial

theorem original9_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original9 n).surfaceBody initial = some final) :
    final.mem "vslice_backward_7" 1 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vslice_backward_6" 1))) := by
  have same : final = (original9Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original9Execution rest n initial).property)
  rw [same]
  exact original9_at_one rest n positive initial

theorem original10_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original10 n).surfaceBody initial = some final) :
    final.mem "vadd_2" 1 = Cell.mk .bf16 (((model rest).binary none .bf16 .add (Cell.read .bf16 (initial.mem "vadd_1" 1)) (Cell.read .bf16 (initial.mem "vslice_backward_7" 1)))) := by
  have same : final = (original10Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original10Execution rest n initial).property)
  rw [same]
  exact original10_at_one rest n positive initial

theorem original11_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (original11 n).surfaceBody initial = some final) :
    final.mem "out" 1 = Cell.mk .bf16 ((Cell.read .bf16 (initial.mem "vadd_2" 1))) := by
  have same : final = (original11Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original11Execution rest n initial).property)
  rw [same]
  exact original11_at_one rest n positive initial

theorem candidate0_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vsub" i.val = Cell.mk .int (Cell.read .int (initial.mem "constant53d3e3c65e" (i.val+1))-1) := by
  have same : final = (candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  exact candidate0_at rest n initial i

theorem candidate1_at_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 n).surfaceBody initial = some final) (i : Fin n) :
    final.mem "candidate_vremainder" i.val = Cell.mk .int (truncRem128 (Cell.read .int (initial.mem "candidate_vsub" i.val))) := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  exact candidate1_at rest n initial i

theorem candidate3_at_one_run (rest : Algebra Carrier) (n : Nat) (positive : 1<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final) :
    final.mem "out" 1 = Cell.mk .bf16 (Cell.read .bf16 (initial.mem "candidate_vindex_fill_1" 0)) := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at_one rest n positive initial

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (input : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl negZero16)
    (left : OriginalTrace rest initial) : left.s11.mem "out" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
  have o1 : left.s1.mem "vslice_backward_1" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := original1_at_one_run rest 256 (by decide) left.s0 left.s1 left.h1
  have o3 : left.s3.mem "vslice_backward_3" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := original3_at_one_run rest 256 (by decide) left.s2 left.s3 left.h3
  have o6 : left.s6.mem "vslice_backward_5" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := original6_at_one_run rest 256 (by decide) left.s5 left.s6 left.h6
  have o4 : left.s4.mem "vadd" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
    rw [original4_at_one_run rest 256 (by decide) left.s3 left.s4 left.h4]
    rw [original3_frame_run rest 256 left.s2 left.s3 left.h3 "vslice_backward_1" 1 (Or.inl (by decide))]
    rw [original2_frame_run rest 64 left.s1 left.s2 left.h2 "vslice_backward_1" 1 (Or.inl (by decide))]
    rw [o1,o3]
    simp only [Cell.read_same,add_zero_zero]
  have o7 : left.s7.mem "vadd_1" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
    rw [original7_at_one_run rest 256 (by decide) left.s6 left.s7 left.h7]
    rw [original6_frame_run rest 256 left.s5 left.s6 left.h6 "vadd" 1 (Or.inl (by decide))]
    rw [original5_frame_run rest 64 left.s4 left.s5 left.h5 "vadd" 1 (Or.inl (by decide))]
    rw [o4,o6]
    simp only [Cell.read_same,add_zero_zero]
  have o8 : left.s8.mem "vslice_backward_6" 1 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
    rw [original8_at_one_run rest 32 (by decide) left.s7 left.s8 left.h8]
    rw [original7_frame_run rest 256 left.s6 left.s7 left.h7 "input0" 0 (Or.inl (by decide))]
    rw [original6_frame_run rest 256 left.s5 left.s6 left.h6 "input0" 0 (Or.inl (by decide))]
    rw [original5_frame_run rest 64 left.s4 left.s5 left.h5 "input0" 0 (Or.inl (by decide))]
    rw [original4_frame_run rest 256 left.s3 left.s4 left.h4 "input0" 0 (Or.inl (by decide))]
    rw [original3_frame_run rest 256 left.s2 left.s3 left.h3 "input0" 0 (Or.inl (by decide))]
    rw [original2_frame_run rest 64 left.s1 left.s2 left.h2 "input0" 0 (Or.inl (by decide))]
    rw [original1_frame_run rest 256 left.s0 left.s1 left.h1 "input0" 0 (Or.inl (by decide))]
    rw [original0_frame_run rest 96 initial left.s0 left.h0 "input0" 0 (Or.inl (by decide))]
    rw [input]
  have o9 : left.s9.mem "vslice_backward_7" 1 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
    rw [original9_at_one_run rest 256 (by decide) left.s8 left.s9 left.h9,o8]
    simp only [Cell.read_same]
  have o10 : left.s10.mem "vadd_2" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) := by
    rw [original10_at_one_run rest 256 (by decide) left.s9 left.s10 left.h10]
    rw [original9_frame_run rest 256 left.s8 left.s9 left.h9 "vadd_1" 1 (Or.inl (by decide))]
    rw [original8_frame_run rest 32 left.s7 left.s8 left.h8 "vadd_1" 1 (Or.inl (by decide))]
    rw [o7,o9]
    simp only [Cell.read_same,add_zero_neg]
  rw [original11_at_one_run rest 256 (by decide) left.s10 left.s11 left.h11,o10]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (input : ∀ k, Cell.read .bf16 (initial.mem "input0" k)=.inl negZero16)
    (constants : ∀ j : Fin 5, Cell.read .int (initial.mem "constant53d3e3c65e" j.val) =
      ([0,16,48,80,128] : List Int).getD j.val 0)
    (right : CandidateTrace rest initial) : right.s3.mem "out" 1 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
  have c0 : ∀ k : Fin 4, right.s0.mem "candidate_vsub" k.val =
      Cell.mk .int (([15,47,79,127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate0_at_run rest 4 initial right.s0 right.h0 k]
    have bound : k.val+1<5 := by have hi := k.isLt; omega
    rw [constants ⟨k.val+1,bound⟩]
    fin_cases k <;> norm_num [List.getD]
  have c1 : ∀ k : Fin 4, right.s1.mem "candidate_vremainder" k.val =
      Cell.mk .int (([15,47,79,127] : List Int).getD k.val 0) := by
    intro k
    rw [candidate1_at_run rest 4 right.s0 right.s1 right.h1 k,c0 k]
    simp only [Cell.read_same]
    fin_cases k <;> norm_num [truncRem128,List.getD]
  have r0 : right.s1.mem "candidate_vremainder" 0 = Cell.mk .int 15 := by simpa [List.getD] using c1 ⟨0,by decide⟩
  have r1 : right.s1.mem "candidate_vremainder" 1 = Cell.mk .int 47 := by simpa [List.getD] using c1 ⟨1,by decide⟩
  have r2 : right.s1.mem "candidate_vremainder" 2 = Cell.mk .int 79 := by simpa [List.getD] using c1 ⟨2,by decide⟩
  have r3 : right.s1.mem "candidate_vremainder" 3 = Cell.mk .int 127 := by simpa [List.getD] using c1 ⟨3,by decide⟩
  have c2 : right.s2.mem "candidate_vindex_fill_1" 0 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
    have same : right.s2 = (FillLoop.execution rest 256 right.s1).val :=
      Option.some.inj (right.h2.symm.trans (FillLoop.execution rest 256 right.s1).property)
    rw [same,FillLoop.execution_at rest 256 right.s1 (⟨0,by decide⟩ : Fin 256)]
    simp [FillLoop.expected,List.range_succ,List.foldl_append,FillLoop.nextValues,
      FillLoop.initialValues,r0,r1,r2,r3,Cell.read_same]
    rw [candidate1_frame_run rest 4 right.s0 right.s1 right.h1 "input0" 0 (Or.inl (by decide))]
    rw [candidate0_frame_run rest 4 initial right.s0 right.h0 "input0" 0 (Or.inl (by decide))]
    rw [input]
  rw [candidate3_at_one_run rest 256 (by decide) right.s2 right.s3 right.h3,c2]
  simp only [Cell.read_same]

#axiomsClean original1_at_one_run

#axiomsClean original3_at_one_run

#axiomsClean original4_at_one_run

#axiomsClean original6_at_one_run

#axiomsClean original7_at_one_run

#axiomsClean original8_at_one_run

#axiomsClean original9_at_one_run

#axiomsClean original10_at_one_run

#axiomsClean original11_at_one_run

#axiomsClean candidate0_at_run

#axiomsClean candidate1_at_run

#axiomsClean candidate3_at_one_run

#axiomsClean original_trace_output

#axiomsClean candidate_trace_output

end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.FillLoop
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
theorem setup_safe (M : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (setup n) initial := by
  simp [setup,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,
    Safety.safeExpr,Safety.safeCompute,Safety.safeOp,Safety.safeAddress,Safety.safeMask,
    Safety.addressSafe,Safety.maskActive,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,numericEq,bop,store,Region.cast,ComputeDType.eraseDType,
    Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,integralMod]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod]
  intro i
  change (i.val/128%2)*128+i.val%128 < bounds "input0"
  omega

theorem body_safe (M : Algebra Carrier) (n lane : Nat)
    (bounds : RegionName → Nat) (hr : 4≤bounds "candidate_vremainder")
    (initial : State Carrier) (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    Safety.traceSafeList (model M) bounds (body n) (initial.setReg "r2_lane" .nat [] (fun _ => lane)) := by
  simp [body,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hr)

theorem tail_safe (M : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hw : n≤bounds "candidate_vindex_fill_1")
    (initial : State Carrier) (values : Values Carrier .bf16 [n])
    (hz : initial.regs .nat [n] "r2_z" = some (fun i => i.1.val))
    (hv : initial.regs .bf16 [n] "r2_value" = some values) :
    Safety.traceSafeList (model M) bounds (tail n) initial := by
  simp [tail,candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,hz,hv]
  try simp only [Safety.safeOp.eq_def]
  repeat' apply And.intro
  all_goals first | exact True.intro | (intro i; exact Nat.lt_of_lt_of_le i.isLt hw)

theorem loop_run (M : Algebra Carrier) (n : Nat) (initial : State Carrier) (t : Trace M n initial) :
    range (model M) "r2_lane" 0 4 1 (body n) t.t0.state = some t.t4.state := by
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h1,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h2,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h3,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte,t.h4,Option.bind_eq_bind,Option.bind_some]
  rw [range]
  simp

theorem trace_safe (M : Algebra Carrier) (n : Nat)
    (bounds : RegionName → Nat) (hx : 256≤bounds "input0") (hr : 4≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill_1") (initial : State Carrier) (t : Trace M n initial) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  rw [decomposition,Safety.traceSafeList_append]
  refine ⟨setup_safe M n bounds hx initial,?_⟩
  intro z hz
  have ez : z=t.t0.state := Option.some.inj (hz.symm.trans t.h0)
  subst z
  have safeRange : Safety.rangeSafe (model M) bounds "r2_lane" 0 4 1 (body n) t.t0.state := by
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 0 bounds hr t.t0.state (expected M n initial 0) t.t0.z t.t0.value,?_⟩
    rw [t.h1]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 1 bounds hr t.t1.state (expected M n initial 1) t.t1.z t.t1.value,?_⟩
    rw [t.h2]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 2 bounds hr t.t2.state (expected M n initial 2) t.t2.z t.t2.value,?_⟩
    rw [t.h3]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp only [Nat.reduceLT,Nat.reduceAdd,Nat.one_ne_zero,↓reduceIte]
    refine ⟨body_safe M n 3 bounds hr t.t3.state (expected M n initial 3) t.t3.z t.t3.value,?_⟩
    rw [t.h4]
    dsimp only
    rw [Safety.rangeSafe_unfold]
    simp
  simp only [List.cons_append,List.nil_append]
  apply Safety.traceSafeList_cons_intro
  · simpa [Safety.stepSafe,Safety.safeOp,evalOp_unfold] using safeRange
  · intro out executed
    simp only [step,evalOp_unfold,Option.bind_eq_bind,Option.bind_some] at executed
    change range (model M) "r2_lane" 0 4 1 (body n) t.t0.state = some out at executed
    have eq : out=t.t4.state := Option.some.inj (executed.symm.trans (loop_run M n initial t))
    subst out
    exact tail_safe M n bounds hw t.t4.state (expected M n initial 4) t.t4.z t.t4.value


#axiomsClean setup_safe
#axiomsClean body_safe
#axiomsClean tail_safe
#axiomsClean trace_safe
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.FillLoop

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original0_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤96)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : n≤bounds "vslice_backward") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 48) % 2) * 128) + ((((i.val % 48) - 1) + 80) % 128)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original1_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 96≤bounds "vslice_backward")
    (hw : n≤bounds "vslice_backward_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 48) + (((i.val % 128) - 80) % 48)) < bounds "vslice_backward" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤64)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : n≤bounds "vslice_backward_2") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 32) % 2) * 128) + ((((i.val % 32) - 1) + 48) % 128)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 64≤bounds "vslice_backward_2")
    (hw : n≤bounds "vslice_backward_3") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 32) + (((i.val % 128) - 48) % 32)) < bounds "vslice_backward_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_3" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original4_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "vslice_backward_1") (hr1 : 256≤bounds "vslice_backward_3")
    (hw : n≤bounds "vadd") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original4 n).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vslice_backward_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vslice_backward_3" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vadd" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original5_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤64)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : n≤bounds "vslice_backward_4") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 32) % 2) * 128) + ((((i.val % 32) - 1) + 16) % 128)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_4" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original6_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 64≤bounds "vslice_backward_4")
    (hw : n≤bounds "vslice_backward_5") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original6 n).surfaceBody initial := by
  simp [original6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 32) + (((i.val % 128) - 16) % 32)) < bounds "vslice_backward_4" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_5" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original7_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "vadd") (hr1 : 256≤bounds "vslice_backward_5")
    (hw : n≤bounds "vadd_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original7 n).surfaceBody initial := by
  simp [original7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vadd" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vslice_backward_5" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vadd_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original8_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤32)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0")
    (hw : n≤bounds "vslice_backward_6") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original8 n).surfaceBody initial := by
  simp [original8,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 16) % 2) * 128) + (((i.val % 16) - 1) % 128)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_6" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original9_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 32≤bounds "vslice_backward_6")
    (hw : n≤bounds "vslice_backward_7") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original9 n).surfaceBody initial := by
  simp [original9,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 16) + (((i.val % 128) - 0) % 16)) < bounds "vslice_backward_6" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vslice_backward_7" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original10_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "vadd_1") (hr1 : 256≤bounds "vslice_backward_7")
    (hw : n≤bounds "vadd_2") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original10 n).surfaceBody initial := by
  simp [original10,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vadd_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vslice_backward_7" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vadd_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original11_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "vadd_2")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original11 n).surfaceBody initial := by
  simp [original11,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (i.val % 128)) < bounds "vadd_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "out" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate0_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤4)
    (bounds : RegionName → Nat) (hr0 : 5≤bounds "constant53d3e3c65e")
    (hw : n≤bounds "candidate_vsub") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate0 n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : (i.val + 1) < bounds "constant53d3e3c65e" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vsub" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate1_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤4)
    (bounds : RegionName → Nat) (hr0 : 4≤bounds "candidate_vsub")
    (hw : n≤bounds "candidate_vremainder") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate1 n).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : i.val < bounds "candidate_vsub" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vremainder" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "input0") (hr1 : 4≤bounds "candidate_vremainder")
    (hw : n≤bounds "candidate_vindex_fill_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  obtain ⟨t⟩ : Nonempty (FillLoop.Trace M n initial) := ⟨FillLoop.trace M n initial⟩
  exact FillLoop.trace_safe M n bounds hr0 hr1 hw initial t

theorem candidate3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤256)
    (bounds : RegionName → Nat) (hr0 : 256≤bounds "candidate_vindex_fill_1")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128) % 2) * 128) + (((i.val % 128) + 127) % 128)) < bounds "candidate_vindex_fill_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "out" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original_trace_safe (M : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 256≤bounds "input0") (hc : 5≤bounds "constant53d3e3c65e")
    (h0 : 96≤bounds "vslice_backward")
    (h1 : 256≤bounds "vslice_backward_1")
    (h2 : 64≤bounds "vslice_backward_2")
    (h3 : 256≤bounds "vslice_backward_3")
    (h4 : 256≤bounds "vadd")
    (h5 : 64≤bounds "vslice_backward_4")
    (h6 : 256≤bounds "vslice_backward_5")
    (h7 : 256≤bounds "vadd_1")
    (h8 : 32≤bounds "vslice_backward_6")
    (h9 : 256≤bounds "vslice_backward_7")
    (h10 : 256≤bounds "vadd_2")
    (h11 : 256≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace M initial) :
    Safety.traceSafeList (model M) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M 96 (by decide) bounds hx h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M 256 (by decide) bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M 64 (by decide) bounds hx h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe M 256 (by decide) bounds h2 h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe M 256 (by decide) bounds h1 h3 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨original5_safe M 64 (by decide) bounds hx h5 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨original6_safe M 256 (by decide) bounds h5 h6 t.s5,?_⟩
  intro z6 hz6
  have eq6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  rw [Safety.traceSafeList_append]
  refine ⟨original7_safe M 256 (by decide) bounds h4 h6 h7 t.s6,?_⟩
  intro z7 hz7
  have eq7 : z7=t.s7 := Option.some.inj (hz7.symm.trans t.h7)
  subst z7
  rw [Safety.traceSafeList_append]
  refine ⟨original8_safe M 32 (by decide) bounds hx h8 t.s7,?_⟩
  intro z8 hz8
  have eq8 : z8=t.s8 := Option.some.inj (hz8.symm.trans t.h8)
  subst z8
  rw [Safety.traceSafeList_append]
  refine ⟨original9_safe M 256 (by decide) bounds h8 h9 t.s8,?_⟩
  intro z9 hz9
  have eq9 : z9=t.s9 := Option.some.inj (hz9.symm.trans t.h9)
  subst z9
  rw [Safety.traceSafeList_append]
  refine ⟨original10_safe M 256 (by decide) bounds h7 h9 h10 t.s9,?_⟩
  intro z10 hz10
  have eq10 : z10=t.s10 := Option.some.inj (hz10.symm.trans t.h10)
  subst z10
  exact original11_safe M 256 (by decide) bounds h10 h11 t.s10

theorem candidate_trace_safe (M : Algebra Carrier) (bounds : RegionName → Nat)
    (hx : 256≤bounds "input0") (hc : 5≤bounds "constant53d3e3c65e")
    (h0 : 4≤bounds "candidate_vsub")
    (h1 : 4≤bounds "candidate_vremainder")
    (h2 : 256≤bounds "candidate_vindex_fill_1")
    (h3 : 256≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace M initial) :
    Safety.traceSafeList (model M) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe M 4 (by decide) bounds hc h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M 4 (by decide) bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe M 256 (by decide) bounds hx h1 h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact candidate3_safe M 256 (by decide) bounds h2 h3 t.s2

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original4_safe

#axiomsClean original5_safe

#axiomsClean original6_safe

#axiomsClean original7_safe

#axiomsClean original8_safe

#axiomsClean original9_safe

#axiomsClean original10_safe

#axiomsClean original11_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource

abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io α

abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.admissible α

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.bf16]

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => .inl negZero16
  · exact fun j => ([0,16,48,80,128] : List Int).getD j.1.val 0

def witnessState : State Carrier where
  mem := fun region offset => if region="constant53d3e3c65e" then
    Cell.mk .int (([0,16,48,80,128] : List Int).getD offset 0) else Cell.mk .bf16 (.inl negZero16)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat := if region ∈ (io Carrier).buffers then 256 else 0

theorem witness_admissible : admissible witnessVals := by intro j; rfl

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "input0"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [5] at j
      change TileShape.linearIndex [5] j < witnessBounds "constant53d3e3c65e"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "constant53d3e3c65e"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
  · intro o j active
    fin_cases o
    change TileIndex [256] at j
    change TileShape.linearIndex [256] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core] using j.1.isLt
  · intro k j active
    fin_cases k
    · change TileIndex [96] at j
      change TileShape.linearIndex [96] j < witnessBounds "vslice_backward"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vslice_backward_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_1"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [64] at j
      change TileShape.linearIndex [64] j < witnessBounds "vslice_backward_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_2"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vslice_backward_3"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_3"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vadd"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [64] at j
      change TileShape.linearIndex [64] j < witnessBounds "vslice_backward_4"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_4"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vslice_backward_5"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_5"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vadd_1"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [32] at j
      change TileShape.linearIndex [32] j < witnessBounds "vslice_backward_6"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_6"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vslice_backward_7"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vslice_backward_7"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "vadd_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "vadd_2"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j < witnessBounds "candidate_vsub"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vsub"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [4] at j
      change TileShape.linearIndex [4] j < witnessBounds "candidate_vremainder"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vremainder"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega
    · change TileIndex [256] at j
      change TileShape.linearIndex [256] j < witnessBounds "candidate_vindex_fill_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      have bound : witnessBounds "candidate_vindex_fill_1"=256 := by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]
      rw [bound]
      have hi := j.1.isLt
      omega

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i
  · rfl
  · change TileIndex [5] at j
    change Cell.mk .int (([0,16,48,80,128] : List Int).getD (TileShape.linearIndex [5] j) 0) =
      Cell.mk .int (([0,16,48,80,128] : List Int).getD j.1.val 0)
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]

theorem output_distinct : Cell.mk .bf16 (.inl zero16 : Carrier) ≠ Cell.mk .bf16 (.inl negZero16 : Carrier) := by
  intro equal
  have words := congrArg (fun c => Cell.read .bf16 c) equal
  simp only [Cell.read_same] at words
  have bits := congrArg (fun c : Carrier => match c with | .inl x => x.bits.toNat | .inr _ => 0) words
  have different : zero16.bits.toNat ≠ negZero16.bits.toNat := by decide +kernel
  exact different bits

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core]) _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 1 = Cell.mk .bf16 (.inl zero16 : Carrier) ∧
    right.mem "out" 1 = Cell.mk .bf16 (.inl negZero16 : Carrier) := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have input : ∀ k, Cell.read .bf16 (seed.mem "input0" k)=.inl negZero16 := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have constants : ∀ j : Fin 5, Cell.read .int (seed.mem "constant53d3e3c65e" j.val) =
      ([0,16,48,80,128] : List Int).getD j.val 0 := by
    intro j
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s11,right.s3,?_,?_,original_trace_output rest seed input left,
    candidate_trace_output rest seed input constants right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.Observation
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
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph.Observation

namespace VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

/-- With the declared five fixed boundaries and BF16 negative-zero data,
the complete original sums in positive-zero padding and returns positive zero.
The candidate mask-and-shift path copies negative zero at output offset one.
Both full programs are safe and successfully executed; the existing typed
word observation distinguishes the outputs. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := Observation.of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change Observation.observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    Observation.observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [Observation.observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨1,by decide⟩ : Fin 256),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.FP.io,VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 1)) = some (mapCell id (right.mem "out" 1)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_mtp_roll_packed_dx.SourceGraph