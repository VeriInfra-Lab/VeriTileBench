import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Triton.Float.CountConversionExact
import VeriTile.Triton.Float.CastExact
import Mathlib.Data.Rat.Cast.Lemmas
import VeriTile.Triton.Float.ExecutionProfile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_muon_param_update.IO
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Meta.Disprove


namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev Carrier := FP.Value .fp32
abbrev scale : Carrier := FP.Value.ofBits .fp32 0x3dcccccd
abbrev decay : Carrier := FP.Value.ofBits .fp32 0x3f7ff972
abbrev positiveCoefficient : Carrier := FP.Value.ofBits .fp32 0x39c1fc8f
abbrev coefficient : Carrier := FP.Value.ofBits .fp32 0xb9c1fc8f
abbrev parameter : Carrier := FP.Value.ofBits .fp32 0x41700000
abbrev input : Carrier := FP.Value.ofBits .fp32 0x3a118125
abbrev scaled : Carrier := FP.Value.ofBits .fp32 0x3fc00000
abbrev weighted : Carrier := FP.Value.ofBits .fp32 0x3a117d6b
abbrev product : Carrier := FP.Value.ofBits .fp32 0xba117d6b
abbrev residual : Carrier := FP.Value.ofBits .fp32 0xad800000
abbrev one : Carrier := FP.Value.ofBits .fp32 0x3f800000
abbrev zero : Carrier := FP.Value.zero .fp32

theorem round_scale : FP.round .fp32 .ieeeValue (1/10 : Rat) = scale := by decide +kernel
theorem round_decay : FP.round .fp32 .ieeeValue (9999/10000 : Rat) = decay := by decide +kernel
theorem round_coefficient : FP.round .fp32 .ieeeValue (37/100000 : Rat) = positiveCoefficient := by decide +kernel
theorem round_neg_coefficient : FP.round .fp32 .ieeeValue (-37/100000 : Rat) = coefficient := by decide +kernel

theorem scale_parameter : FP.mul .ieeeValue parameter scale = scaled := by decide +kernel

theorem scaled_storage : FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue scaled) = scaled := by decide +kernel

theorem decay_input : FP.mul .ieeeValue input decay = weighted := by decide +kernel

theorem one_coefficient : FP.mul .ieeeValue one coefficient = coefficient := by decide +kernel

theorem coefficient_scaled : FP.mul .ieeeValue coefficient scaled = product := by decide +kernel

theorem separate_zero : FP.add .ieeeValue weighted product = zero := by decide +kernel

theorem fused_residual : FP.fma .ieeeValue coefficient scaled weighted = residual := by decide +kernel

theorem distinct : zero ≠ residual := by decide +kernel

#axiomsClean round_scale
#axiomsClean round_decay
#axiomsClean round_coefficient
#axiomsClean round_neg_coefficient
#axiomsClean scale_parameter
#axiomsClean scaled_storage
#axiomsClean decay_input
#axiomsClean one_coefficient
#axiomsClean coefficient_scaled
#axiomsClean separate_zero
#axiomsClean fused_residual
#axiomsClean distinct
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- FP32 scalar operations use the existing strict IEEE software profile.
BF16 storage is represented by narrowing and exact widening in the common
FP32 carrier. The source same-format copies retain their operands. -/
def base (rest : Algebra Carrier) : Algebra Carrier := by
  classical
  let scalar := FP.Software.scalarFP32 rest
  exact {scalar with
    literal := fun p dtype x =>
      if FP.Software.fp32Context p dtype then
        if x=0.1 then scale
        else if x=0.9999 then decay
        else if x=0.00037 then positiveCoefficient
        else if x= -0.00037 then coefficient
        else scalar.literal p dtype x
      else scalar.literal p dtype x
    fromNat := fun p n => if p=some .fp32 then FP.round .fp32 .ieeeValue (n : Rat) else scalar.fromNat p n
    fromInt := fun p n => if p=some .fp32 then FP.round .fp32 .ieeeValue (n : Rat) else scalar.fromInt p n
    cast := fun p src dst x =>
      if src=dst then x
      else if (src=.real ∨ src=.fp32) ∧ dst=.bf16 ∧ FP.Software.fp32Context p src then
        FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue x)
      else if src=.bf16 ∧ FP.Software.fp32Context p dst then x
      else if FP.Software.fp32Context p src ∧ FP.Software.fp32Context p dst then x
      else scalar.cast p src dst x }

def model (rest : Algebra Carrier) : Algebra Carrier := (base rest).withDefaultPrecision .fp32

/-- The exact rational values written by the source decimals. -/
theorem scale_real : (0.1 : ℝ) = ((1/10 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 1 Bool.true 1]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)
theorem decay_real : (0.9999 : ℝ) = ((9999/10000 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 9999 Bool.true 4]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)
theorem coefficient_real : (0.00037 : ℝ) = ((37/100000 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 37 Bool.true 5]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)

theorem literal_scale (rest : Algebra Carrier) : (model rest).literal none .real 0.1 = scale := by
  simp [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_decay (rest : Algebra Carrier) : (model rest).literal none .real 0.9999 = decay := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_coefficient (rest : Algebra Carrier) : (model rest).literal none .real 0.00037 = positiveCoefficient := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_neg_coefficient (rest : Algebra Carrier) : (model rest).literal none .real (-0.00037) = coefficient := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]

theorem model_mul (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .mul a b = FP.mul .ieeeValue a b := rfl
theorem model_add (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .add a b = FP.add .ieeeValue a b := rfl
theorem model_neg (rest : Algebra Carrier) (a : Carrier) :
    (model rest).unary none (.neg .real) a = a.neg := rfl
theorem model_nat (rest : Algebra Carrier) (n : Nat) :
    (model rest).fromNat none n = FP.round .fp32 .ieeeValue (n : Rat) := rfl
theorem model_int (rest : Algebra Carrier) (n : Int) :
    (model rest).fromInt none n = FP.round .fp32 .ieeeValue (n : Rat) := rfl
theorem model_nat_one (rest : Algebra Carrier) : (model rest).fromNat none 1 = one := by
  rw [model_nat]
  exact FP.CountConversion.Exact.fromNat_one
theorem model_int_one (rest : Algebra Carrier) : (model rest).fromInt none 1 = one := by
  rw [model_int,show ((1 : Int) : Rat)=1 by norm_num]
  exact FP.CountConversion.Exact.fromNat_one

theorem model_cast_same (rest : Algebra Carrier) (p : Option ComputeDType) (dtype : FloatDType) (a : Carrier) :
    (model rest).cast p dtype dtype a = a := by simp [model,Algebra.withDefaultPrecision,base]
theorem model_narrow (rest : Algebra Carrier) (a : Carrier) :
    (model rest).cast none .real .bf16 a = FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue a) := rfl
theorem model_widen (rest : Algebra Carrier) (a : Carrier) :
    (model rest).cast none .bf16 .real a = a := rfl
theorem model_fma (rest : Algebra Carrier) : (model rest).fma .fp32 = some (FP.fma .ieeeValue) := rfl

#axiomsClean scale_real
#axiomsClean decay_real
#axiomsClean coefficient_real
#axiomsClean literal_scale
#axiomsClean literal_decay
#axiomsClean literal_coefficient
#axiomsClean literal_neg_coefficient
#axiomsClean model_mul
#axiomsClean model_add
#axiomsClean model_neg
#axiomsClean model_nat
#axiomsClean model_int
#axiomsClean model_nat_one
#axiomsClean model_int_one
#axiomsClean model_cast_same
#axiomsClean model_narrow
#axiomsClean model_widen
#axiomsClean model_fma
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def originalSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vaddcmul_ptr : RegionName := "vaddcmul"
  triton {
    r0_z = tl.arange($(386199))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(386199)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(386199))
    r1_value = tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(386199)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(386199))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) * 0.9999)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(386199)])
    tl.store($(vmul_1_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(386199))
    r3_value = tl.load($(vto_copy_ptr) + ((((r3_z / $(128733)) % $(3)) * $(128733)) + (((r3_z / $(517)) % $(249)) * $(517)) + (r3_z % $(517))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(386199)])
    tl.store($(vto_copy_1_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(386199))
    r4_value = (tl.load($(vmul_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32) + $(1) * -0.00037 * tl.load($(vto_copy_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(386199)])
    tl.store($(vaddcmul_ptr) + r4_z, r4_value)
    z = tl.arange($(386199))
    value = tl.load($(vaddcmul_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(386199)])
    tl.store($(out_ptr) + z, value)
  }

def original0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vmul_ptr : RegionName := "vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
  }

def original0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original0Execution

def original1 (n : Nat) : ComputeKernel :=
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vto_copy_ptr) + r1_z, r1_value)
  }

def original1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original1 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original1Execution

def original2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vmul_1_ptr : RegionName := "vmul_1"
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) * 0.9999)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vmul_1_ptr) + r2_z, r2_value)
  }

def original2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original2 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original2Execution

def original3 (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := "vto_copy"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(vto_copy_ptr) + ((((r3_z / $(128733)) % $(3)) * $(128733)) + (((r3_z / $(517)) % $(249)) * $(517)) + (r3_z % $(517))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vto_copy_1_ptr) + r3_z, r3_value)
  }

def original3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original3Execution

def original4 (n : Nat) : ComputeKernel :=
  let vmul_1_ptr : RegionName := "vmul_1"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let vaddcmul_ptr : RegionName := "vaddcmul"
  triton {
    r4_z = tl.arange($(n))
    r4_value = (tl.load($(vmul_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32) + $(1) * -0.00037 * tl.load($(vto_copy_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vaddcmul_ptr) + r4_z, r4_value)
  }

def original4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original4 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original4Execution

def original5 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vaddcmul_ptr : RegionName := "vaddcmul"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vaddcmul_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def original5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (original5 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [original5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean original5Execution

theorem original_stages : originalSource.surfaceBody =
    (original0 386199).surfaceBody ++ ((original1 386199).surfaceBody ++ ((original2 386199).surfaceBody ++ ((original3 386199).surfaceBody ++ ((original4 386199).surfaceBody ++ ((original5 386199).surfaceBody))))) := by rfl

def candidateSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let vto_copy_ptr : RegionName := "vto_copy"
  let vmul_1_ptr : RegionName := "vmul_1"
  let vto_copy_1_ptr : RegionName := "vto_copy_1"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  triton {
    r0_z = tl.arange($(386199))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(386199)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(386199))
    r1_value = tl.load($(candidate_vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(386199)])
    tl.store($(candidate_vto_copy_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(386199))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) * 0.9999)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(386199)])
    tl.store($(candidate_vmul_1_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(386199))
    r3_value = tl.load($(candidate_vto_copy_ptr) + ((((r3_z / $(128733)) % $(3)) * $(128733)) + (((r3_z / $(517)) % $(249)) * $(517)) + (r3_z % $(517))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(386199)])
    tl.store($(candidate_vto_copy_1_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(386199))
    r4_value = tl.fma(tl.cast(-0.00037, tl.float32), tl.cast(tl.load($(candidate_vto_copy_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vmul_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32), tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(386199)])
    tl.store($(candidate_vfma_ptr) + r4_z, r4_value)
    z = tl.arange($(386199))
    value = tl.load($(candidate_vfma_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(386199)])
    tl.store($(out_ptr) + z, value)
  }

def candidate0 (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  triton {
    r0_z = tl.arange($(n))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
  }

def candidate0Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate0 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate0,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate0Execution

def candidate1 (n : Nat) : ComputeKernel :=
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  triton {
    r1_z = tl.arange($(n))
    r1_value = tl.load($(candidate_vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)
    r1_value = r1_value.to(tl.bfloat16)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vto_copy_ptr) + r1_z, r1_value)
  }

def candidate1Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate1 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate1,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate1Execution

def candidate2 (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) * 0.9999)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vmul_1_ptr) + r2_z, r2_value)
  }

def candidate2Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate2 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate2,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate2Execution

def candidate3 (n : Nat) : ComputeKernel :=
  let candidate_vto_copy_ptr : RegionName := "candidate_vto_copy"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = tl.load($(candidate_vto_copy_ptr) + ((((r3_z / $(128733)) % $(3)) * $(128733)) + (((r3_z / $(517)) % $(249)) * $(517)) + (r3_z % $(517))), dtype=tl.bfloat16)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vto_copy_1_ptr) + r3_z, r3_value)
  }

def candidate3Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate3 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate3,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate3Execution

def candidate4 (n : Nat) : ComputeKernel :=
  let candidate_vmul_1_ptr : RegionName := "candidate_vmul_1"
  let candidate_vto_copy_1_ptr : RegionName := "candidate_vto_copy_1"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.fma(tl.cast(-0.00037, tl.float32), tl.cast(tl.load($(candidate_vto_copy_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vmul_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32), tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vfma_ptr) + r4_z, r4_value)
  }

def candidate4Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate4 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate4,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate4Execution

def candidate5 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vfma_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate5Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate5 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate5,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate5Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 386199).surfaceBody ++ ((candidate1 386199).surfaceBody ++ ((candidate2 386199).surfaceBody ++ ((candidate3 386199).surfaceBody ++ ((candidate4 386199).surfaceBody ++ ((candidate5 386199).surfaceBody))))) := by rfl

#axiomsClean original_stages
#axiomsClean candidate_stages
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem model_load (rest : Algebra Carrier) (a : Carrier) : (model rest).fp32Load a = a := rfl
theorem coefficient_neg : positiveCoefficient.neg = coefficient := by decide +kernel
theorem literal_one (rest : Algebra Carrier) : (model rest).literal none .real 1 = one := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.scalarFP32,FP.Software.fp32Context]

theorem explicit_literal (rest : Algebra Carrier) (x : ℝ) :
    (model rest).literal (some .fp32) .real x = (model rest).literal none .real x := rfl
theorem explicit_binary (rest : Algebra Carrier) (op : Binary) (x y : Carrier) :
    (model rest).binary (some .fp32) .real op x y = (model rest).binary none .real op x y := rfl
theorem explicit_unary (rest : Algebra Carrier) (op : Unary) (x : Carrier) :
    (model rest).unary (some .fp32) op x = (model rest).unary none op x := rfl
theorem explicit_nat (rest : Algebra Carrier) (x : Nat) :
    (model rest).fromNat (some .fp32) x = (model rest).fromNat none x := rfl
theorem explicit_int (rest : Algebra Carrier) (x : Int) :
    (model rest).fromInt (some .fp32) x = (model rest).fromInt none x := rfl


theorem original0_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original0Execution rest n initial).val.mem "vmul" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale) := by
  simp only [original0Execution]
  rw [dense_at n "vmul" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original0_at_zero

theorem original1_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original1Execution rest n initial).val.mem "vto_copy" 0 = Cell.mk .bf16 (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (Cell.read .real (initial.mem "vmul" 0)))) := by
  simp only [original1Execution]
  rw [dense_at n "vto_copy" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original1_at_zero

theorem original2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original2Execution rest n initial).val.mem "vmul_1" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "input0" 0)) decay) := by
  simp only [original2Execution]
  rw [dense_at n "vmul_1" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original2_at_zero

theorem original3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original3Execution rest n initial).val.mem "vto_copy_1" 0 = Cell.mk .real ((Cell.read .bf16 (initial.mem "vto_copy" 0))) := by
  simp only [original3Execution]
  rw [dense_at n "vto_copy_1" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original3_at_zero

theorem original4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original4Execution rest n initial).val.mem "vaddcmul" 0 = Cell.mk .real (FP.add .ieeeValue (Cell.read .real (initial.mem "vmul_1" 0)) (FP.mul .ieeeValue coefficient (Cell.read .real (initial.mem "vto_copy_1" 0)))) := by
  simp only [original4Execution]
  rw [dense_at n "vaddcmul" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original4_at_zero

theorem original5_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original5Execution rest n initial).val.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "vaddcmul" 0))) := by
  simp only [original5Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean original5_at_zero

theorem candidate0_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate0Execution rest n initial).val.mem "candidate_vmul" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vmul" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate0_at_zero

theorem candidate1_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate1Execution rest n initial).val.mem "candidate_vto_copy" 0 = Cell.mk .bf16 (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (Cell.read .real (initial.mem "candidate_vmul" 0)))) := by
  simp only [candidate1Execution]
  rw [dense_at n "candidate_vto_copy" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate1_at_zero

theorem candidate2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate2Execution rest n initial).val.mem "candidate_vmul_1" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "input0" 0)) decay) := by
  simp only [candidate2Execution]
  rw [dense_at n "candidate_vmul_1" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate2_at_zero

theorem candidate3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate3Execution rest n initial).val.mem "candidate_vto_copy_1" 0 = Cell.mk .real ((Cell.read .bf16 (initial.mem "candidate_vto_copy" 0))) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vto_copy_1" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate3_at_zero

theorem candidate4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate4Execution rest n initial).val.mem "candidate_vfma" 0 = Cell.mk .real (FP.fma .ieeeValue coefficient (Cell.read .real (initial.mem "candidate_vto_copy_1" 0)) (Cell.read .real (initial.mem "candidate_vmul_1" 0))) := by
  simp only [candidate4Execution]
  rw [dense_at n "candidate_vfma" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate4_at_zero

theorem candidate5_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate5Execution rest n initial).val.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vfma" 0))) := by
  simp only [candidate5Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_decay,literal_coefficient,literal_neg_coefficient,coefficient_neg,
    model_narrow,model_widen,one_coefficient]
  try rfl
#axiomsClean candidate5_at_zero

#axiomsClean model_load
#axiomsClean coefficient_neg
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false


structure OriginalTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  h0 : run (model rest) (original0 386199).surfaceBody initial = some s0
  h1 : run (model rest) (original1 386199).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 386199).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 386199).surfaceBody s2 = some s3
  h4 : run (model rest) (original4 386199).surfaceBody s3 = some s4
  h5 : run (model rest) (original5 386199).surfaceBody s4 = some s5

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 386199 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 386199 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 386199 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 386199 s2
  obtain ⟨s4,h4⟩ := original4Execution rest 386199 s3
  obtain ⟨s5,h5⟩ := original5Execution rest 386199 s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) : run (model rest) originalSource.surfaceBody initial = some t.s5 := by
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
  exact t.h5

theorem original0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  simp only [original0Execution]
  exact dense_frame n "vmul" _ _ q offset outside
#axiomsClean original0_frame_run

theorem original1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vto_copy" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vmul_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame n "vmul_1" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vto_copy_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "vto_copy_1" _ _ q offset outside
#axiomsClean original3_frame_run

theorem original4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vaddcmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  simp only [original4Execution]
  exact dense_frame n "vaddcmul" _ _ q offset outside
#axiomsClean original4_frame_run

theorem original5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  simp only [original5Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean original5_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  h0 : run (model rest) (candidate0 386199).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 386199).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 386199).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 386199).surfaceBody s2 = some s3
  h4 : run (model rest) (candidate4 386199).surfaceBody s3 = some s4
  h5 : run (model rest) (candidate5 386199).surfaceBody s4 = some s5

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 386199 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 386199 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 386199 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 386199 s2
  obtain ⟨s4,h4⟩ := candidate4Execution rest 386199 s3
  obtain ⟨s5,h5⟩ := candidate5Execution rest 386199 s4
  exact ⟨s0,s1,s2,s3,s4,s5,h0,h1,h2,h3,h4,h5⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) : run (model rest) candidateSource.surfaceBody initial = some t.s5 := by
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
  exact t.h5

theorem candidate0_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  simp only [candidate0Execution]
  exact dense_frame n "candidate_vmul" _ _ q offset outside
#axiomsClean candidate0_frame_run

theorem candidate1_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact dense_frame n "candidate_vto_copy" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vmul_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame n "candidate_vmul_1" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vto_copy_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vto_copy_1" _ _ q offset outside
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vfma" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  simp only [candidate4Execution]
  exact dense_frame n "candidate_vfma" _ _ q offset outside
#axiomsClean candidate4_frame_run

theorem candidate5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  simp only [candidate5Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean candidate5_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original0_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final) :
    final.mem "vmul" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale) := by
  have same : final = (original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  exact original0_at_zero rest n positive initial

theorem original1_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final) :
    final.mem "vto_copy" 0 = Cell.mk .bf16 (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (Cell.read .real (initial.mem "vmul" 0)))) := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  exact original1_at_zero rest n positive initial

theorem original2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final) :
    final.mem "vmul_1" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "input0" 0)) decay) := by
  have same : final = (original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  exact original2_at_zero rest n positive initial

theorem original3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final) :
    final.mem "vto_copy_1" 0 = Cell.mk .real ((Cell.read .bf16 (initial.mem "vto_copy" 0))) := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at_zero rest n positive initial

theorem original4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original4 n).surfaceBody initial = some final) :
    final.mem "vaddcmul" 0 = Cell.mk .real (FP.add .ieeeValue (Cell.read .real (initial.mem "vmul_1" 0)) (FP.mul .ieeeValue coefficient (Cell.read .real (initial.mem "vto_copy_1" 0)))) := by
  have same : final = (original4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original4Execution rest n initial).property)
  rw [same]
  exact original4_at_zero rest n positive initial

theorem original5_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original5 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "vaddcmul" 0))) := by
  have same : final = (original5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original5Execution rest n initial).property)
  rw [same]
  exact original5_at_zero rest n positive initial

theorem candidate0_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final) :
    final.mem "candidate_vmul" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale) := by
  have same : final = (candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  exact candidate0_at_zero rest n positive initial

theorem candidate1_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 n).surfaceBody initial = some final) :
    final.mem "candidate_vto_copy" 0 = Cell.mk .bf16 (FP.cast .fp32 .ieeeValue (FP.cast .bf16 .ieeeValue (Cell.read .real (initial.mem "candidate_vmul" 0)))) := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  exact candidate1_at_zero rest n positive initial

theorem candidate2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final) :
    final.mem "candidate_vmul_1" 0 = Cell.mk .real (FP.mul .ieeeValue (Cell.read .real (initial.mem "input0" 0)) decay) := by
  have same : final = (candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  exact candidate2_at_zero rest n positive initial

theorem candidate3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final) :
    final.mem "candidate_vto_copy_1" 0 = Cell.mk .real ((Cell.read .bf16 (initial.mem "candidate_vto_copy" 0))) := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at_zero rest n positive initial

theorem candidate4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final) :
    final.mem "candidate_vfma" 0 = Cell.mk .real (FP.fma .ieeeValue coefficient (Cell.read .real (initial.mem "candidate_vto_copy_1" 0)) (Cell.read .real (initial.mem "candidate_vmul_1" 0))) := by
  have same : final = (candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  exact candidate4_at_zero rest n positive initial

theorem candidate5_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vfma" 0))) := by
  have same : final = (candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  exact candidate5_at_zero rest n positive initial

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (params : ∀ k, Cell.read .real (initial.mem "parameter0" k)=parameter)
    (data : ∀ k, Cell.read .real (initial.mem "input0" k)=input)
    (t : OriginalTrace rest initial) : t.s5.mem "out" 0 = Cell.mk .real zero := by
  have v0 : t.s0.mem "vmul" 0 = Cell.mk .real scaled := by
    rw [original0_at_run rest 386199 (by decide) initial t.s0 t.h0,params,scale_parameter]
  have v1 : t.s1.mem "vto_copy" 0 = Cell.mk .bf16 scaled := by
    rw [original1_at_run rest 386199 (by decide) t.s0 t.s1 t.h1,v0]
    simp only [Cell.read_same,scaled_storage]
  have v2 : t.s2.mem "vmul_1" 0 = Cell.mk .real weighted := by
    rw [original2_at_run rest 386199 (by decide) t.s1 t.s2 t.h2]
    rw [original1_frame_run rest 386199 t.s0 t.s1 t.h1 "input0" 0 (Or.inl (by decide))]
    rw [original0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    rw [data,decay_input]
  have v3 : t.s3.mem "vto_copy_1" 0 = Cell.mk .real scaled := by
    rw [original3_at_run rest 386199 (by decide) t.s2 t.s3 t.h3]
    rw [original2_frame_run rest 386199 t.s1 t.s2 t.h2 "vto_copy" 0 (Or.inl (by decide))]
    rw [v1]
    simp only [Cell.read_same]
  have v4 : t.s4.mem "vaddcmul" 0 = Cell.mk .real zero := by
    rw [original4_at_run rest 386199 (by decide) t.s3 t.s4 t.h4]
    rw [original3_frame_run rest 386199 t.s2 t.s3 t.h3 "vmul_1" 0 (Or.inl (by decide))]
    rw [v2,v3]
    simp only [Cell.read_same,coefficient_scaled,separate_zero]
  rw [original5_at_run rest 386199 (by decide) t.s4 t.s5 t.h5,v4]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (params : ∀ k, Cell.read .real (initial.mem "parameter0" k)=parameter)
    (data : ∀ k, Cell.read .real (initial.mem "input0" k)=input)
    (t : CandidateTrace rest initial) : t.s5.mem "out" 0 = Cell.mk .real residual := by
  have v0 : t.s0.mem "candidate_vmul" 0 = Cell.mk .real scaled := by
    rw [candidate0_at_run rest 386199 (by decide) initial t.s0 t.h0,params,scale_parameter]
  have v1 : t.s1.mem "candidate_vto_copy" 0 = Cell.mk .bf16 scaled := by
    rw [candidate1_at_run rest 386199 (by decide) t.s0 t.s1 t.h1,v0]
    simp only [Cell.read_same,scaled_storage]
  have v2 : t.s2.mem "candidate_vmul_1" 0 = Cell.mk .real weighted := by
    rw [candidate2_at_run rest 386199 (by decide) t.s1 t.s2 t.h2]
    rw [candidate1_frame_run rest 386199 t.s0 t.s1 t.h1 "input0" 0 (Or.inl (by decide))]
    rw [candidate0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    rw [data,decay_input]
  have v3 : t.s3.mem "candidate_vto_copy_1" 0 = Cell.mk .real scaled := by
    rw [candidate3_at_run rest 386199 (by decide) t.s2 t.s3 t.h3]
    rw [candidate2_frame_run rest 386199 t.s1 t.s2 t.h2 "candidate_vto_copy" 0 (Or.inl (by decide))]
    rw [v1]
    simp only [Cell.read_same]
  have v4 : t.s4.mem "candidate_vfma" 0 = Cell.mk .real residual := by
    rw [candidate4_at_run rest 386199 (by decide) t.s3 t.s4 t.h4]
    rw [candidate3_frame_run rest 386199 t.s2 t.s3 t.h3 "candidate_vmul_1" 0 (Or.inl (by decide))]
    rw [v2,v3]
    simp only [Cell.read_same,fused_residual]
  rw [candidate5_at_run rest 386199 (by decide) t.s4 t.s5 t.h5,v4]
  simp only [Cell.read_same]

#axiomsClean original0_at_run

#axiomsClean original1_at_run

#axiomsClean original2_at_run

#axiomsClean original3_at_run

#axiomsClean original4_at_run

#axiomsClean original5_at_run

#axiomsClean original_trace_output

#axiomsClean candidate0_at_run

#axiomsClean candidate1_at_run

#axiomsClean candidate2_at_run

#axiomsClean candidate3_at_run

#axiomsClean candidate4_at_run

#axiomsClean candidate5_at_run

#axiomsClean candidate_trace_output

end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original0_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "parameter0")
    (hw : n≤bounds "vmul") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original0 n).surfaceBody initial := by
  simp [original0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "parameter0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original1_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vmul")
    (hw : n≤bounds "vto_copy") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original1 n).surfaceBody initial := by
  simp [original1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vto_copy" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "input0")
    (hw : n≤bounds "vmul_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original2 n).surfaceBody initial := by
  simp [original2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vmul_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vto_copy")
    (hw : n≤bounds "vto_copy_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original3 n).surfaceBody initial := by
  simp [original3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vto_copy" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vto_copy_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original4_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vmul_1") (hr1 : 386199≤bounds "vto_copy_1")
    (hw : n≤bounds "vaddcmul") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original4 n).surfaceBody initial := by
  simp [original4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vmul_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vto_copy_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vaddcmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original5_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vaddcmul")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (original5 n).surfaceBody initial := by
  simp [original5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vaddcmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "out" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate0_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "parameter0")
    (hw : n≤bounds "candidate_vmul") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate0 n).surfaceBody initial := by
  simp [candidate0,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "parameter0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate1_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vmul")
    (hw : n≤bounds "candidate_vto_copy") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate1 n).surfaceBody initial := by
  simp [candidate1,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vto_copy" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "input0")
    (hw : n≤bounds "candidate_vmul_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate2 n).surfaceBody initial := by
  simp [candidate2,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vmul_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vto_copy")
    (hw : n≤bounds "candidate_vto_copy_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate3 n).surfaceBody initial := by
  simp [candidate3,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vto_copy" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vto_copy_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate4_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vto_copy_1") (hr1 : 386199≤bounds "candidate_vmul_1")
    (hw : n≤bounds "candidate_vfma") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate4 n).surfaceBody initial := by
  simp [candidate4,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vto_copy_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vmul_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vfma" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate5_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vfma")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate5 n).surfaceBody initial := by
  simp [candidate5,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
    Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,step,evalExpr,
    evalComputeOp,evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,store,Region.cast,
    ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,State.scatter_regs,
    integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  try simp only [Safety.safeOp.eq_def]
  try simp [Safety.safeAddress,Safety.safeMask,Safety.addressSafe,Safety.maskActive,
    evalOp_unfold,State.setReg,numeric,numericEq,numericLt,numericLe,natLt,natLe,bop,Region.cast,Option.bind,
    Broadcast.leftIndex,Broadcast.rightIndex,integralMod,integralFloorDiv,IntegerExpr.sameShape,model_fma]
  repeat' apply And.intro
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vfma" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "out" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original_trace_safe (M : Algebra Carrier) (bounds : RegionName → Nat)
    (hp : 386199≤bounds "parameter0") (hx : 386199≤bounds "input0")
    (h0 : 386199≤bounds "vmul")
    (h1 : 386199≤bounds "vto_copy")
    (h2 : 386199≤bounds "vmul_1")
    (h3 : 386199≤bounds "vto_copy_1")
    (h4 : 386199≤bounds "vaddcmul")
    (h5 : 386199≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace M initial) :
    Safety.traceSafeList (model M) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M 386199 (by decide) bounds hp h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M 386199 (by decide) bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M 386199 (by decide) bounds hx h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨original3_safe M 386199 (by decide) bounds h1 h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨original4_safe M 386199 (by decide) bounds h2 h3 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact original5_safe M 386199 (by decide) bounds h4 h5 t.s4

theorem candidate_trace_safe (M : Algebra Carrier) (bounds : RegionName → Nat)
    (hp : 386199≤bounds "parameter0") (hx : 386199≤bounds "input0")
    (h0 : 386199≤bounds "candidate_vmul")
    (h1 : 386199≤bounds "candidate_vto_copy")
    (h2 : 386199≤bounds "candidate_vmul_1")
    (h3 : 386199≤bounds "candidate_vto_copy_1")
    (h4 : 386199≤bounds "candidate_vfma")
    (h5 : 386199≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace M initial) :
    Safety.traceSafeList (model M) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe M 386199 (by decide) bounds hp h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M 386199 (by decide) bounds h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe M 386199 (by decide) bounds hx h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe M 386199 (by decide) bounds h1 h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe M 386199 (by decide) bounds h3 h2 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  exact candidate5_safe M 386199 (by decide) bounds h4 h5 t.s4

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original4_safe

#axiomsClean original5_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate4_safe

#axiomsClean candidate5_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.admissible α

def pipeline (rest : Algebra Carrier) (candidate : Bool)
    (allowed : (io Carrier).Inputs → Prop) (domain : FP.Guarded.Domain Carrier) :
    ProgramIO.GuardedProgram (io Carrier) (fun vals => admissible vals ∧ allowed vals) domain where
  jobs := [{kernel := source candidate,backend := model rest,pids := fun _ => 0}]
  outputPrecision := [.fp32]

def witnessVals : (io Carrier).Inputs := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
  · exact fun _ => parameter
  · exact fun _ => input

def witnessState : State Carrier where
  mem := fun region _ => Cell.mk .real (if region="parameter0" then parameter else input)
  regs := fun _ _ _ => none
  pids := fun _ => 0
  numPids := fun _ => 1
  undef := fun d _ _ => defaultValue d

def witnessBounds (region : RegionName) : Nat := if region ∈ (io Carrier).buffers then 386199 else 0

theorem witness_admissible : admissible witnessVals := by trivial

theorem witness_in_bounds : (io Carrier).InBounds witnessBounds witnessVals := by
  refine ⟨?_,?_,?_,?_⟩
  · intro region outside
    simp only [witnessBounds,if_neg outside]
  · intro i j active
    fin_cases i
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "parameter0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [386199] at j
    change TileShape.linearIndex [386199] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
  · intro k j active
    fin_cases k
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vto_copy"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vmul_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vto_copy_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vaddcmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vto_copy"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vmul_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vto_copy_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vfma"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core] using j.1.isLt

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i <;> rfl

theorem output_distinct : Cell.mk .real zero ≠ Cell.mk .real residual := by
  intro equal
  have words := congrArg (fun c => Cell.read .real c) equal
  simp only [Cell.read_same] at words
  exact distinct words

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core]) _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 0 = Cell.mk .real zero ∧ right.mem "out" 0 = Cell.mk .real residual := by
  let job : Invocation Carrier := {kernel := source Bool.false,backend := model rest,pids := fun _ => 0}
  let seed := job.initial witnessState
  obtain ⟨left⟩ : Nonempty (OriginalTrace rest seed) := ⟨originalTrace rest seed⟩
  obtain ⟨right⟩ : Nonempty (CandidateTrace rest seed) := ⟨candidateTrace rest seed⟩
  have params : ∀ k, Cell.read .real (seed.mem "parameter0" k)=parameter := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  have data : ∀ k, Cell.read .real (seed.mem "input0" k)=input := by
    intro k
    simp [seed,Invocation.initial_mem,witnessState,Cell.read_same]
  refine ⟨left.s5,right.s5,?_,?_,original_trace_output rest seed params data left,
    candidate_trace_output rest seed params data right⟩
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using original_trace_run rest seed left
  · simpa [source,runSchedule_singleton,Invocation.run,FP.Structural.exec,seed,job] using candidate_trace_run rest seed right

#axiomsClean witness_admissible
#axiomsClean witness_in_bounds
#axiomsClean witness_input_cells
#axiomsClean output_distinct
#axiomsClean witness_safe
#axiomsClean witness_outputs
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.Observation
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
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph.Observation

namespace VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

/-- On the complete declared FP32 inputs, parameter0 is 15 and input0 has
word 0x3a118125. Both full programs execute safely. Separate multiply/add
cancels to zero; explicit FMA returns word 0xad800000 (-2^-36). The selected
strict word interpretation and the unchanged typed observation distinguish
these values. This does not refute a two-gates admission of FMA contraction. -/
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
    ((⟨0,by decide⟩ : Fin 386199),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_param_update.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_muon_param_update.SourceGraph