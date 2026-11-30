import VeriTile.Triton.Float.ScalarBackend
import VeriTile.Triton.Float.CountConversionExact
import VeriTile.Triton.Float.CastExact
import Mathlib.Data.Rat.Cast.Lemmas
import VeriTile.Triton.Float.ExecutionProfile
import bench.support.FP.PointwiseScratch
import bench.pretrain_kernels.tasks.local_muon_momentum_update.IO
import Mathlib.Tactic.FinCases
import VeriTile.Triton.Float.GuardedProgramIO
import VeriTile.Meta.Disprove
import bench.bug_detection.tasks.ben_embedding_onehot.Proofs.FP.SourceGraph


namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
open VeriTile Triton
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev Carrier := FP.Value .fp32
abbrev scale : Carrier := FP.Value.ofBits .fp32 0x3dcccccd
abbrev momentum : Carrier := FP.Value.ofBits .fp32 0x3f733333
abbrev smooth : Carrier := FP.Value.ofBits .fp32 0x3d4ccccd
abbrev negSmooth : Carrier := FP.Value.ofBits .fp32 0xbd4ccccd
abbrev complement : Carrier := FP.Value.ofBits .fp32 0x3d4cccd0
abbrev one : Carrier := FP.Value.ofBits .fp32 0x3f800000
abbrev zero : Carrier := FP.Value.zero .fp32
abbrev parameter := zero
abbrev input := one
abbrev negMomentum : Carrier := FP.Value.ofBits .fp32 0xbf733333
abbrev originalResult : Carrier := FP.Value.ofBits .fp32 0x3dc7ae18
abbrev candidateResult : Carrier := FP.Value.ofBits .fp32 0x3dc7ae16

theorem round_scale : FP.round .fp32 .ieeeValue (1/10 : Rat) = scale := by decide +kernel
theorem round_momentum : FP.round .fp32 .ieeeValue (95/100 : Rat) = momentum := by decide +kernel
theorem round_smooth : FP.round .fp32 .ieeeValue (50000000000000044/1000000000000000000 : Rat) = smooth := by decide +kernel
theorem round_neg_smooth : FP.round .fp32 .ieeeValue (-50000000000000044/1000000000000000000 : Rat) = negSmooth := by decide +kernel

theorem scale_parameter : FP.mul .ieeeValue parameter scale = zero := by decide +kernel
theorem sub_one_zero : FP.sub .ieeeValue one zero = one := by decide +kernel
theorem mul_one_smooth : FP.mul .ieeeValue one smooth = smooth := by decide +kernel
theorem add_zero_smooth : FP.add .ieeeValue zero smooth = smooth := by decide +kernel
theorem smooth_sub_one : FP.sub .ieeeValue smooth one = negMomentum := by decide +kernel
theorem original_result : FP.add .ieeeValue one (FP.mul .ieeeValue negMomentum momentum) = originalResult := by decide +kernel
theorem fused_first : FP.fma .ieeeValue smooth one zero = smooth := by decide +kernel
theorem sub_complement : FP.sub .ieeeValue one momentum = complement := by decide +kernel
theorem fused_second : FP.fma .ieeeValue complement.neg negMomentum smooth = candidateResult := by decide +kernel
theorem distinct : originalResult ≠ candidateResult := by decide +kernel

#axiomsClean round_scale
#axiomsClean round_momentum
#axiomsClean round_smooth
#axiomsClean round_neg_smooth
#axiomsClean scale_parameter
#axiomsClean sub_one_zero
#axiomsClean mul_one_smooth
#axiomsClean add_zero_smooth
#axiomsClean smooth_sub_one
#axiomsClean original_result
#axiomsClean fused_first
#axiomsClean sub_complement
#axiomsClean fused_second
#axiomsClean distinct
end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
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
        else if x=0.95 then momentum
        else if x=0.050000000000000044 then smooth
        else if x= -0.050000000000000044 then negSmooth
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
theorem momentum_real : (0.95 : ℝ) = ((95/100 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 95 Bool.true 2]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)
theorem smooth_real : (0.050000000000000044 : ℝ) = ((50000000000000044/1000000000000000000 : Rat) : ℝ) := by
  rw [←Rat.cast_ofScientific (K := ℝ) 50000000000000044 Bool.true 18]
  exact congrArg (fun q : Rat => (q : ℝ)) (by decide +kernel)

theorem literal_scale (rest : Algebra Carrier) : (model rest).literal none .real 0.1 = scale := by
  simp [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_momentum (rest : Algebra Carrier) : (model rest).literal none .real 0.95 = momentum := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_smooth (rest : Algebra Carrier) : (model rest).literal none .real 0.050000000000000044 = smooth := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]
theorem literal_neg_smooth (rest : Algebra Carrier) : (model rest).literal none .real (-0.050000000000000044) = negSmooth := by
  norm_num [model,Algebra.withDefaultPrecision,resolvePrecision,base,FP.Software.fp32Context]

theorem model_mul (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .mul a b = FP.mul .ieeeValue a b := rfl
theorem model_sub (rest : Algebra Carrier) (a b : Carrier) :
    (model rest).binary none .real .sub a b = FP.sub .ieeeValue a b := rfl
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
#axiomsClean momentum_real
#axiomsClean smooth_real
#axiomsClean literal_scale
#axiomsClean literal_momentum
#axiomsClean literal_smooth
#axiomsClean literal_neg_smooth
#axiomsClean model_mul
#axiomsClean model_sub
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
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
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
  let vlerp_ptr : RegionName := "vlerp"
  let vlerp_1_ptr : RegionName := "vlerp_1"
  triton {
    r0_z = tl.arange($(386199))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(386199)])
    tl.store($(vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(386199))
    r1_value = (tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) + (tl.load($(input0_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) - tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)) * 0.050000000000000044)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(386199)])
    tl.store($(vlerp_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(386199))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) + (tl.load($(vlerp_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) - tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32)) * 0.95)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(386199)])
    tl.store($(vlerp_1_ptr) + r2_z, r2_value)
    z = tl.arange($(386199))
    value = tl.load($(vlerp_1_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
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
  let input0_ptr : RegionName := "input0"
  let vmul_ptr : RegionName := "vmul"
  let vlerp_ptr : RegionName := "vlerp"
  triton {
    r1_z = tl.arange($(n))
    r1_value = (tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) + (tl.load($(input0_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) - tl.load($(vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32)) * 0.050000000000000044)
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vlerp_ptr) + r1_z, r1_value)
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
  let vlerp_ptr : RegionName := "vlerp"
  let vlerp_1_ptr : RegionName := "vlerp_1"
  triton {
    r2_z = tl.arange($(n))
    r2_value = (tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) + (tl.load($(vlerp_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32) - tl.load($(input0_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32)) * 0.95)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vlerp_1_ptr) + r2_z, r2_value)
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
  let out_ptr : RegionName := "out"
  let vlerp_1_ptr : RegionName := "vlerp_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vlerp_1_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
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

theorem original_stages : originalSource.surfaceBody =
    (original0 386199).surfaceBody ++ ((original1 386199).surfaceBody ++ ((original2 386199).surfaceBody ++ ((original3 386199).surfaceBody))) := by rfl

def candidateSource : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let out_ptr : RegionName := "out"
  let vmul_ptr : RegionName := "vmul"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  let candidate_vfma_1_ptr : RegionName := "candidate_vfma_1"
  triton {
    r0_z = tl.arange($(386199))
    r0_value = (tl.load($(parameter0_ptr) + ((((r0_z / $(128733)) % $(3)) * $(128733)) + (((r0_z / $(517)) % $(249)) * $(517)) + (r0_z % $(517))), dtype=tl.float32) * 0.1)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(386199)])
    tl.store($(candidate_vmul_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(386199))
    r1_value = (tl.load($(input0_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) - tl.load($(candidate_vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(386199)])
    tl.store($(candidate_vsub_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(386199))
    r2_value = tl.fma(tl.cast(0.050000000000000044, tl.float32), tl.cast(tl.load($(candidate_vsub_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vmul_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32), tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(386199)])
    tl.store($(candidate_vfma_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(386199))
    r3_value = (1.0 - 0.95)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(386199)])
    tl.store($(candidate_vsub_1_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(386199))
    r4_value = -tl.load($(candidate_vsub_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(386199)])
    tl.store($(candidate_vneg_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(386199))
    r5_value = (tl.load($(candidate_vfma_ptr) + ((((r5_z / $(128733)) % $(3)) * $(128733)) + (((r5_z / $(517)) % $(249)) * $(517)) + (r5_z % $(517))), dtype=tl.float32) - tl.load($(input0_ptr) + ((((r5_z / $(128733)) % $(3)) * $(128733)) + (((r5_z / $(517)) % $(249)) * $(517)) + (r5_z % $(517))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(386199)])
    tl.store($(candidate_vsub_2_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(386199))
    r6_value = tl.fma(tl.cast(tl.load($(candidate_vneg_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vsub_2_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vfma_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(386199)])
    tl.store($(candidate_vfma_1_ptr) + r6_z, r6_value)
    z = tl.arange($(386199))
    value = tl.load($(candidate_vfma_1_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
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
  let input0_ptr : RegionName := "input0"
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  triton {
    r1_z = tl.arange($(n))
    r1_value = (tl.load($(input0_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32) - tl.load($(candidate_vmul_ptr) + ((((r1_z / $(128733)) % $(3)) * $(128733)) + (((r1_z / $(517)) % $(249)) * $(517)) + (r1_z % $(517))), dtype=tl.float32))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(candidate_vsub_ptr) + r1_z, r1_value)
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
  let candidate_vmul_ptr : RegionName := "candidate_vmul"
  let candidate_vsub_ptr : RegionName := "candidate_vsub"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  triton {
    r2_z = tl.arange($(n))
    r2_value = tl.fma(tl.cast(0.050000000000000044, tl.float32), tl.cast(tl.load($(candidate_vsub_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vmul_ptr) + ((((r2_z / $(128733)) % $(3)) * $(128733)) + (((r2_z / $(517)) % $(249)) * $(517)) + (r2_z % $(517))), dtype=tl.float32), tl.float32))
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(candidate_vfma_ptr) + r2_z, r2_value)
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
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (1.0 - 0.95)
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(candidate_vsub_1_ptr) + r3_z, r3_value)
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
  let candidate_vsub_1_ptr : RegionName := "candidate_vsub_1"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  triton {
    r4_z = tl.arange($(n))
    r4_value = -tl.load($(candidate_vsub_1_ptr) + ((((r4_z / $(128733)) % $(3)) * $(128733)) + (((r4_z / $(517)) % $(249)) * $(517)) + (r4_z % $(517))), dtype=tl.float32)
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(candidate_vneg_ptr) + r4_z, r4_value)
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
  let input0_ptr : RegionName := "input0"
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  triton {
    r5_z = tl.arange($(n))
    r5_value = (tl.load($(candidate_vfma_ptr) + ((((r5_z / $(128733)) % $(3)) * $(128733)) + (((r5_z / $(517)) % $(249)) * $(517)) + (r5_z % $(517))), dtype=tl.float32) - tl.load($(input0_ptr) + ((((r5_z / $(128733)) % $(3)) * $(128733)) + (((r5_z / $(517)) % $(249)) * $(517)) + (r5_z % $(517))), dtype=tl.float32))
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(candidate_vsub_2_ptr) + r5_z, r5_value)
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

def candidate6 (n : Nat) : ComputeKernel :=
  let candidate_vfma_ptr : RegionName := "candidate_vfma"
  let candidate_vneg_ptr : RegionName := "candidate_vneg"
  let candidate_vsub_2_ptr : RegionName := "candidate_vsub_2"
  let candidate_vfma_1_ptr : RegionName := "candidate_vfma_1"
  triton {
    r6_z = tl.arange($(n))
    r6_value = tl.fma(tl.cast(tl.load($(candidate_vneg_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vsub_2_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32), tl.cast(tl.load($(candidate_vfma_ptr) + ((((r6_z / $(128733)) % $(3)) * $(128733)) + (((r6_z / $(517)) % $(249)) * $(517)) + (r6_z % $(517))), dtype=tl.float32), tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(candidate_vfma_1_ptr) + r6_z, r6_value)
  }

def candidate6Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate6 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate6,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate6Execution

def candidate7 (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let candidate_vfma_1_ptr : RegionName := "candidate_vfma_1"
  triton {
    z = tl.arange($(n))
    value = tl.load($(candidate_vfma_1_ptr) + ((((z / $(128733)) % $(3)) * $(128733)) + (((z / $(517)) % $(249)) * $(517)) + (z % $(517))), dtype=tl.float32)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def candidate7Execution (rest : Algebra Carrier) (n : Nat) (initial : State Carrier) :
    {final : State Carrier // run (model rest) (candidate7 n).surfaceBody initial = some final} := by
  refine ⟨?_, ?_⟩
  swap
  simp [candidate7,ComputeKernel.surfaceBody,run,step,evalExpr,evalComputeOp,evalOp_unfold,
    State.setReg,numeric,integralMod,integralFloorDiv,numericLt,numericLe,natLt,natLe,numericEq,bop,store,
    Region.cast,ComputeDType.eraseDType,Broadcast.leftIndex,Broadcast.rightIndex,Option.bind,
    State.scatter_regs,model_fma]
  rfl
#axiomsClean candidate7Execution

theorem candidate_stages : candidateSource.surfaceBody =
    (candidate0 386199).surfaceBody ++ ((candidate1 386199).surfaceBody ++ ((candidate2 386199).surfaceBody ++ ((candidate3 386199).surfaceBody ++ ((candidate4 386199).surfaceBody ++ ((candidate5 386199).surfaceBody ++ ((candidate6 386199).surfaceBody ++ ((candidate7 386199).surfaceBody))))))) := by rfl

#axiomsClean original_stages
#axiomsClean candidate_stages
end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem model_load (rest : Algebra Carrier) (a : Carrier) : (model rest).fp32Load a = a := rfl
theorem coefficient_neg : smooth.neg = negSmooth := by decide +kernel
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
    (original0Execution rest n initial).val.mem "vmul" 0 = Cell.mk .real ((FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale)) := by
  simp only [original0Execution]
  rw [dense_at n "vmul" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean original0_at_zero

theorem original1_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original1Execution rest n initial).val.mem "vlerp" 0 = Cell.mk .real ((FP.add .ieeeValue (Cell.read .real (initial.mem "vmul" 0)) (FP.mul .ieeeValue (FP.sub .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (Cell.read .real (initial.mem "vmul" 0))) smooth))) := by
  simp only [original1Execution]
  rw [dense_at n "vlerp" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean original1_at_zero

theorem original2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original2Execution rest n initial).val.mem "vlerp_1" 0 = Cell.mk .real ((FP.add .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (FP.mul .ieeeValue (FP.sub .ieeeValue (Cell.read .real (initial.mem "vlerp" 0)) (Cell.read .real (initial.mem "input0" 0))) momentum))) := by
  simp only [original2Execution]
  rw [dense_at n "vlerp_1" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean original2_at_zero

theorem original3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (original3Execution rest n initial).val.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "vlerp_1" 0))) := by
  simp only [original3Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean original3_at_zero

theorem candidate0_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate0Execution rest n initial).val.mem "candidate_vmul" 0 = Cell.mk .real ((FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale)) := by
  simp only [candidate0Execution]
  rw [dense_at n "candidate_vmul" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate0_at_zero

theorem candidate1_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate1Execution rest n initial).val.mem "candidate_vsub" 0 = Cell.mk .real ((FP.sub .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (Cell.read .real (initial.mem "candidate_vmul" 0)))) := by
  simp only [candidate1Execution]
  rw [dense_at n "candidate_vsub" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate1_at_zero

theorem candidate2_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate2Execution rest n initial).val.mem "candidate_vfma" 0 = Cell.mk .real (FP.fma .ieeeValue smooth (Cell.read .real (initial.mem "candidate_vsub" 0)) (Cell.read .real (initial.mem "candidate_vmul" 0))) := by
  simp only [candidate2Execution]
  rw [dense_at n "candidate_vfma" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate2_at_zero

theorem candidate3_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate3Execution rest n initial).val.mem "candidate_vsub_1" 0 = Cell.mk .real ((FP.sub .ieeeValue one momentum)) := by
  simp only [candidate3Execution]
  rw [dense_at n "candidate_vsub_1" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate3_at_zero

theorem candidate4_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate4Execution rest n initial).val.mem "candidate_vneg" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vsub_1" 0)).neg) := by
  simp only [candidate4Execution]
  rw [dense_at n "candidate_vneg" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate4_at_zero

theorem candidate5_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate5Execution rest n initial).val.mem "candidate_vsub_2" 0 = Cell.mk .real ((FP.sub .ieeeValue (Cell.read .real (initial.mem "candidate_vfma" 0)) (Cell.read .real (initial.mem "input0" 0)))) := by
  simp only [candidate5Execution]
  rw [dense_at n "candidate_vsub_2" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate5_at_zero

theorem candidate6_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate6Execution rest n initial).val.mem "candidate_vfma_1" 0 = Cell.mk .real (FP.fma .ieeeValue (Cell.read .real (initial.mem "candidate_vneg" 0)) (Cell.read .real (initial.mem "candidate_vsub_2" 0)) (Cell.read .real (initial.mem "candidate_vfma" 0))) := by
  simp only [candidate6Execution]
  rw [dense_at n "candidate_vfma_1" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate6_at_zero

theorem candidate7_at_zero (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial : State Carrier) :
    (candidate7Execution rest n initial).val.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vfma_1" 0))) := by
  simp only [candidate7Execution]
  rw [dense_at n "out" _ _ 0 positive]
  simp only [show (1.0 : ℝ)=1 by norm_num,explicit_literal,explicit_binary,explicit_unary,explicit_nat,explicit_int,id_eq,
    ofFloat,toFloat,Cell.read_same,integralMod,integralFloorDiv,numeric,bop,
    Broadcast.leftIndex,Broadcast.rightIndex,Nat.zero_div,Nat.zero_mod,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    model_cast_same,model_load,model_mul,model_add,model_sub,model_neg,model_nat_one,model_int_one,
    literal_one,literal_scale,literal_momentum,literal_smooth,literal_neg_smooth,coefficient_neg]
  try rfl
#axiomsClean candidate7_at_zero

end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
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
  h0 : run (model rest) (original0 386199).surfaceBody initial = some s0
  h1 : run (model rest) (original1 386199).surfaceBody s0 = some s1
  h2 : run (model rest) (original2 386199).surfaceBody s1 = some s2
  h3 : run (model rest) (original3 386199).surfaceBody s2 = some s3

def originalTrace (rest : Algebra Carrier) (initial : State Carrier) : OriginalTrace rest initial := by
  obtain ⟨s0,h0⟩ := original0Execution rest 386199 initial
  obtain ⟨s1,h1⟩ := original1Execution rest 386199 s0
  obtain ⟨s2,h2⟩ := original2Execution rest 386199 s1
  obtain ⟨s3,h3⟩ := original3Execution rest 386199 s2
  exact ⟨s0,s1,s2,s3,h0,h1,h2,h3⟩

theorem original_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : OriginalTrace rest initial) : run (model rest) originalSource.surfaceBody initial = some t.s3 := by
  rw [original_stages]
  rw [run_append,t.h0]
  simp only [Option.bind_some]
  rw [run_append,t.h1]
  simp only [Option.bind_some]
  rw [run_append,t.h2]
  simp only [Option.bind_some]
  exact t.h3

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
    (q : RegionName) (offset : Nat) (outside : q≠"vlerp" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  simp only [original1Execution]
  exact dense_frame n "vlerp" _ _ q offset outside
#axiomsClean original1_frame_run

theorem original2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"vlerp_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  simp only [original2Execution]
  exact dense_frame n "vlerp_1" _ _ q offset outside
#axiomsClean original2_frame_run

theorem original3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  simp only [original3Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean original3_frame_run

#axiomsClean originalTrace
#axiomsClean original_trace_run

structure CandidateTrace (rest : Algebra Carrier) (initial : State Carrier) where
  s0 : State Carrier
  s1 : State Carrier
  s2 : State Carrier
  s3 : State Carrier
  s4 : State Carrier
  s5 : State Carrier
  s6 : State Carrier
  s7 : State Carrier
  h0 : run (model rest) (candidate0 386199).surfaceBody initial = some s0
  h1 : run (model rest) (candidate1 386199).surfaceBody s0 = some s1
  h2 : run (model rest) (candidate2 386199).surfaceBody s1 = some s2
  h3 : run (model rest) (candidate3 386199).surfaceBody s2 = some s3
  h4 : run (model rest) (candidate4 386199).surfaceBody s3 = some s4
  h5 : run (model rest) (candidate5 386199).surfaceBody s4 = some s5
  h6 : run (model rest) (candidate6 386199).surfaceBody s5 = some s6
  h7 : run (model rest) (candidate7 386199).surfaceBody s6 = some s7

def candidateTrace (rest : Algebra Carrier) (initial : State Carrier) : CandidateTrace rest initial := by
  obtain ⟨s0,h0⟩ := candidate0Execution rest 386199 initial
  obtain ⟨s1,h1⟩ := candidate1Execution rest 386199 s0
  obtain ⟨s2,h2⟩ := candidate2Execution rest 386199 s1
  obtain ⟨s3,h3⟩ := candidate3Execution rest 386199 s2
  obtain ⟨s4,h4⟩ := candidate4Execution rest 386199 s3
  obtain ⟨s5,h5⟩ := candidate5Execution rest 386199 s4
  obtain ⟨s6,h6⟩ := candidate6Execution rest 386199 s5
  obtain ⟨s7,h7⟩ := candidate7Execution rest 386199 s6
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem candidate_trace_run (rest : Algebra Carrier) (initial : State Carrier)
    (t : CandidateTrace rest initial) : run (model rest) candidateSource.surfaceBody initial = some t.s7 := by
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
  exact t.h7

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
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  simp only [candidate1Execution]
  exact dense_frame n "candidate_vsub" _ _ q offset outside
#axiomsClean candidate1_frame_run

theorem candidate2_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vfma" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  simp only [candidate2Execution]
  exact dense_frame n "candidate_vfma" _ _ q offset outside
#axiomsClean candidate2_frame_run

theorem candidate3_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  simp only [candidate3Execution]
  exact dense_frame n "candidate_vsub_1" _ _ q offset outside
#axiomsClean candidate3_frame_run

theorem candidate4_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vneg" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  simp only [candidate4Execution]
  exact dense_frame n "candidate_vneg" _ _ q offset outside
#axiomsClean candidate4_frame_run

theorem candidate5_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vsub_2" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  simp only [candidate5Execution]
  exact dense_frame n "candidate_vsub_2" _ _ q offset outside
#axiomsClean candidate5_frame_run

theorem candidate6_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate6 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"candidate_vfma_1" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate6Execution rest n initial).property)
  rw [same]
  simp only [candidate6Execution]
  exact dense_frame n "candidate_vfma_1" _ _ q offset outside
#axiomsClean candidate6_frame_run

theorem candidate7_frame_run (rest : Algebra Carrier) (n : Nat) (initial final : State Carrier)
    (executed : run (model rest) (candidate7 n).surfaceBody initial = some final)
    (q : RegionName) (offset : Nat) (outside : q≠"out" ∨ n≤offset) :
    final.mem q offset = initial.mem q offset := by
  have same : final = (candidate7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate7Execution rest n initial).property)
  rw [same]
  simp only [candidate7Execution]
  exact dense_frame n "out" _ _ q offset outside
#axiomsClean candidate7_frame_run

#axiomsClean candidateTrace
#axiomsClean candidate_trace_run

end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem original0_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original0 n).surfaceBody initial = some final) :
    final.mem "vmul" 0 = Cell.mk .real ((FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale)) := by
  have same : final = (original0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original0Execution rest n initial).property)
  rw [same]
  exact original0_at_zero rest n positive initial

theorem original1_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original1 n).surfaceBody initial = some final) :
    final.mem "vlerp" 0 = Cell.mk .real ((FP.add .ieeeValue (Cell.read .real (initial.mem "vmul" 0)) (FP.mul .ieeeValue (FP.sub .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (Cell.read .real (initial.mem "vmul" 0))) smooth))) := by
  have same : final = (original1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original1Execution rest n initial).property)
  rw [same]
  exact original1_at_zero rest n positive initial

theorem original2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original2 n).surfaceBody initial = some final) :
    final.mem "vlerp_1" 0 = Cell.mk .real ((FP.add .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (FP.mul .ieeeValue (FP.sub .ieeeValue (Cell.read .real (initial.mem "vlerp" 0)) (Cell.read .real (initial.mem "input0" 0))) momentum))) := by
  have same : final = (original2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original2Execution rest n initial).property)
  rw [same]
  exact original2_at_zero rest n positive initial

theorem original3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (original3 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "vlerp_1" 0))) := by
  have same : final = (original3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (original3Execution rest n initial).property)
  rw [same]
  exact original3_at_zero rest n positive initial

theorem candidate0_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate0 n).surfaceBody initial = some final) :
    final.mem "candidate_vmul" 0 = Cell.mk .real ((FP.mul .ieeeValue (Cell.read .real (initial.mem "parameter0" 0)) scale)) := by
  have same : final = (candidate0Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate0Execution rest n initial).property)
  rw [same]
  exact candidate0_at_zero rest n positive initial

theorem candidate1_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate1 n).surfaceBody initial = some final) :
    final.mem "candidate_vsub" 0 = Cell.mk .real ((FP.sub .ieeeValue (Cell.read .real (initial.mem "input0" 0)) (Cell.read .real (initial.mem "candidate_vmul" 0)))) := by
  have same : final = (candidate1Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate1Execution rest n initial).property)
  rw [same]
  exact candidate1_at_zero rest n positive initial

theorem candidate2_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate2 n).surfaceBody initial = some final) :
    final.mem "candidate_vfma" 0 = Cell.mk .real (FP.fma .ieeeValue smooth (Cell.read .real (initial.mem "candidate_vsub" 0)) (Cell.read .real (initial.mem "candidate_vmul" 0))) := by
  have same : final = (candidate2Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate2Execution rest n initial).property)
  rw [same]
  exact candidate2_at_zero rest n positive initial

theorem candidate3_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate3 n).surfaceBody initial = some final) :
    final.mem "candidate_vsub_1" 0 = Cell.mk .real ((FP.sub .ieeeValue one momentum)) := by
  have same : final = (candidate3Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate3Execution rest n initial).property)
  rw [same]
  exact candidate3_at_zero rest n positive initial

theorem candidate4_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate4 n).surfaceBody initial = some final) :
    final.mem "candidate_vneg" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vsub_1" 0)).neg) := by
  have same : final = (candidate4Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate4Execution rest n initial).property)
  rw [same]
  exact candidate4_at_zero rest n positive initial

theorem candidate5_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate5 n).surfaceBody initial = some final) :
    final.mem "candidate_vsub_2" 0 = Cell.mk .real ((FP.sub .ieeeValue (Cell.read .real (initial.mem "candidate_vfma" 0)) (Cell.read .real (initial.mem "input0" 0)))) := by
  have same : final = (candidate5Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate5Execution rest n initial).property)
  rw [same]
  exact candidate5_at_zero rest n positive initial

theorem candidate6_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate6 n).surfaceBody initial = some final) :
    final.mem "candidate_vfma_1" 0 = Cell.mk .real (FP.fma .ieeeValue (Cell.read .real (initial.mem "candidate_vneg" 0)) (Cell.read .real (initial.mem "candidate_vsub_2" 0)) (Cell.read .real (initial.mem "candidate_vfma" 0))) := by
  have same : final = (candidate6Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate6Execution rest n initial).property)
  rw [same]
  exact candidate6_at_zero rest n positive initial

theorem candidate7_at_run (rest : Algebra Carrier) (n : Nat) (positive : 0<n) (initial final : State Carrier)
    (executed : run (model rest) (candidate7 n).surfaceBody initial = some final) :
    final.mem "out" 0 = Cell.mk .real ((Cell.read .real (initial.mem "candidate_vfma_1" 0))) := by
  have same : final = (candidate7Execution rest n initial).val :=
    Option.some.inj (executed.symm.trans (candidate7Execution rest n initial).property)
  rw [same]
  exact candidate7_at_zero rest n positive initial

theorem original_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (params : ∀ k, Cell.read .real (initial.mem "parameter0" k)=parameter)
    (data : ∀ k, Cell.read .real (initial.mem "input0" k)=input)
    (t : OriginalTrace rest initial) : t.s3.mem "out" 0 = Cell.mk .real originalResult := by
  have v0 : t.s0.mem "vmul" 0 = Cell.mk .real zero := by
    rw [original0_at_run rest 386199 (by decide) initial t.s0 t.h0,params,scale_parameter]
  have v1 : t.s1.mem "vlerp" 0 = Cell.mk .real smooth := by
    rw [original1_at_run rest 386199 (by decide) t.s0 t.s1 t.h1]
    rw [original0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    simp only [v0,data,Cell.read_same,input,sub_one_zero,mul_one_smooth,add_zero_smooth]
  have v2 : t.s2.mem "vlerp_1" 0 = Cell.mk .real originalResult := by
    rw [original2_at_run rest 386199 (by decide) t.s1 t.s2 t.h2]
    rw [original1_frame_run rest 386199 t.s0 t.s1 t.h1 "input0" 0 (Or.inl (by decide))]
    rw [original0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    simp only [v1,data,Cell.read_same,input,smooth_sub_one,original_result]
  rw [original3_at_run rest 386199 (by decide) t.s2 t.s3 t.h3,v2]
  simp only [Cell.read_same]

theorem candidate_trace_output (rest : Algebra Carrier) (initial : State Carrier)
    (params : ∀ k, Cell.read .real (initial.mem "parameter0" k)=parameter)
    (data : ∀ k, Cell.read .real (initial.mem "input0" k)=input)
    (t : CandidateTrace rest initial) : t.s7.mem "out" 0 = Cell.mk .real candidateResult := by
  have v0 : t.s0.mem "candidate_vmul" 0 = Cell.mk .real zero := by
    rw [candidate0_at_run rest 386199 (by decide) initial t.s0 t.h0,params,scale_parameter]
  have v1 : t.s1.mem "candidate_vsub" 0 = Cell.mk .real one := by
    rw [candidate1_at_run rest 386199 (by decide) t.s0 t.s1 t.h1]
    rw [candidate0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    simp only [v0,data,Cell.read_same,input,sub_one_zero]
  have v2 : t.s2.mem "candidate_vfma" 0 = Cell.mk .real smooth := by
    rw [candidate2_at_run rest 386199 (by decide) t.s1 t.s2 t.h2]
    rw [candidate1_frame_run rest 386199 t.s0 t.s1 t.h1 "candidate_vmul" 0 (Or.inl (by decide))]
    simp only [v1,v0,Cell.read_same,fused_first]
  have v3 : t.s3.mem "candidate_vsub_1" 0 = Cell.mk .real complement := by
    rw [candidate3_at_run rest 386199 (by decide) t.s2 t.s3 t.h3,sub_complement]
  have v4 : t.s4.mem "candidate_vneg" 0 = Cell.mk .real complement.neg := by
    rw [candidate4_at_run rest 386199 (by decide) t.s3 t.s4 t.h4,v3]
    simp only [Cell.read_same]
  have v5 : t.s5.mem "candidate_vsub_2" 0 = Cell.mk .real negMomentum := by
    rw [candidate5_at_run rest 386199 (by decide) t.s4 t.s5 t.h5]
    rw [candidate4_frame_run rest 386199 t.s3 t.s4 t.h4 "candidate_vfma" 0 (Or.inl (by decide))]
    rw [candidate3_frame_run rest 386199 t.s2 t.s3 t.h3 "candidate_vfma" 0 (Or.inl (by decide))]
    rw [candidate4_frame_run rest 386199 t.s3 t.s4 t.h4 "input0" 0 (Or.inl (by decide))]
    rw [candidate3_frame_run rest 386199 t.s2 t.s3 t.h3 "input0" 0 (Or.inl (by decide))]
    rw [candidate2_frame_run rest 386199 t.s1 t.s2 t.h2 "input0" 0 (Or.inl (by decide))]
    rw [candidate1_frame_run rest 386199 t.s0 t.s1 t.h1 "input0" 0 (Or.inl (by decide))]
    rw [candidate0_frame_run rest 386199 initial t.s0 t.h0 "input0" 0 (Or.inl (by decide))]
    simp only [v2,data,Cell.read_same,input,smooth_sub_one]
  have v6 : t.s6.mem "candidate_vfma_1" 0 = Cell.mk .real candidateResult := by
    rw [candidate6_at_run rest 386199 (by decide) t.s5 t.s6 t.h6]
    rw [candidate5_frame_run rest 386199 t.s4 t.s5 t.h5 "candidate_vneg" 0 (Or.inl (by decide))]
    rw [candidate5_frame_run rest 386199 t.s4 t.s5 t.h5 "candidate_vfma" 0 (Or.inl (by decide))]
    rw [candidate4_frame_run rest 386199 t.s3 t.s4 t.h4 "candidate_vfma" 0 (Or.inl (by decide))]
    rw [candidate3_frame_run rest 386199 t.s2 t.s3 t.h3 "candidate_vfma" 0 (Or.inl (by decide))]
    simp only [v4,v5,v2,Cell.read_same,fused_second]
  rw [candidate7_at_run rest 386199 (by decide) t.s6 t.s7 t.h7,v6]
  simp only [Cell.read_same]

#axiomsClean original0_at_run

#axiomsClean original1_at_run

#axiomsClean original2_at_run

#axiomsClean original3_at_run

#axiomsClean original_trace_output

#axiomsClean candidate0_at_run

#axiomsClean candidate1_at_run

#axiomsClean candidate2_at_run

#axiomsClean candidate3_at_run

#axiomsClean candidate4_at_run

#axiomsClean candidate5_at_run

#axiomsClean candidate6_at_run

#axiomsClean candidate7_at_run

#axiomsClean candidate_trace_output

end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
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
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vmul") (hr1 : 386199≤bounds "input0")
    (hw : n≤bounds "vlerp") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vlerp" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "input0") (hr1 : 386199≤bounds "vlerp")
    (hw : n≤bounds "vlerp_1") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vlerp" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "vlerp_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem original3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "vlerp_1")
    (hw : n≤bounds "out") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "vlerp_1" := by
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
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "input0") (hr1 : 386199≤bounds "candidate_vmul")
    (hw : n≤bounds "candidate_vsub") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vsub" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate2_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vsub") (hr1 : 386199≤bounds "candidate_vmul")
    (hw : n≤bounds "candidate_vfma") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vsub" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vmul" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vfma" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate3_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat)
    (hw : n≤bounds "candidate_vsub_1") (initial : State Carrier) :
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
    have addressBound : i.val < bounds "candidate_vsub_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate4_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vsub_1")
    (hw : n≤bounds "candidate_vneg") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vsub_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vneg" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate5_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vfma") (hr1 : 386199≤bounds "input0")
    (hw : n≤bounds "candidate_vsub_2") (initial : State Carrier) :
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "input0" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vsub_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate6_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vneg") (hr1 : 386199≤bounds "candidate_vsub_2") (hr2 : 386199≤bounds "candidate_vfma")
    (hw : n≤bounds "candidate_vfma_1") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate6 n).surfaceBody initial := by
  simp [candidate6,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vneg" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vsub_2" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vfma" := by
      have hi := i.isLt
      omega
    simpa using addressBound
  · intro i
    have addressBound : i.val < bounds "candidate_vfma_1" := by
      have hi := i.isLt
      omega
    simpa using addressBound

theorem candidate7_safe (M : Algebra Carrier) (n : Nat) (bounded : n≤386199)
    (bounds : RegionName → Nat) (hr0 : 386199≤bounds "candidate_vfma_1")
    (hw : n≤bounds "out") (initial : State Carrier) :
    Safety.traceSafeList (model M) bounds (candidate7 n).surfaceBody initial := by
  simp [candidate7,ComputeKernel.surfaceBody,Safety.traceSafeList,Safety.stepSafe,Safety.safeExpr,Safety.safeCompute,Safety.safeOp,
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
    have addressBound : ((((i.val / 128733) % 3) * 128733) + (((i.val / 517) % 249) * 517) + (i.val % 517)) < bounds "candidate_vfma_1" := by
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
    (h1 : 386199≤bounds "vlerp")
    (h2 : 386199≤bounds "vlerp_1")
    (h3 : 386199≤bounds "out")
    (initial : State Carrier) (t : OriginalTrace M initial) :
    Safety.traceSafeList (model M) bounds originalSource.surfaceBody initial := by
  rw [original_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨original0_safe M 386199 (by decide) bounds hp h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨original1_safe M 386199 (by decide) bounds h0 hx h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨original2_safe M 386199 (by decide) bounds hx h1 h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  exact original3_safe M 386199 (by decide) bounds h2 h3 t.s2

theorem candidate_trace_safe (M : Algebra Carrier) (bounds : RegionName → Nat)
    (hp : 386199≤bounds "parameter0") (hx : 386199≤bounds "input0")
    (h0 : 386199≤bounds "candidate_vmul")
    (h1 : 386199≤bounds "candidate_vsub")
    (h2 : 386199≤bounds "candidate_vfma")
    (h3 : 386199≤bounds "candidate_vsub_1")
    (h4 : 386199≤bounds "candidate_vneg")
    (h5 : 386199≤bounds "candidate_vsub_2")
    (h6 : 386199≤bounds "candidate_vfma_1")
    (h7 : 386199≤bounds "out")
    (initial : State Carrier) (t : CandidateTrace M initial) :
    Safety.traceSafeList (model M) bounds candidateSource.surfaceBody initial := by
  rw [candidate_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨candidate0_safe M 386199 (by decide) bounds hp h0 initial,?_⟩
  intro z0 hz0
  have eq0 : z0=t.s0 := Option.some.inj (hz0.symm.trans t.h0)
  subst z0
  rw [Safety.traceSafeList_append]
  refine ⟨candidate1_safe M 386199 (by decide) bounds hx h0 h1 t.s0,?_⟩
  intro z1 hz1
  have eq1 : z1=t.s1 := Option.some.inj (hz1.symm.trans t.h1)
  subst z1
  rw [Safety.traceSafeList_append]
  refine ⟨candidate2_safe M 386199 (by decide) bounds h1 h0 h2 t.s1,?_⟩
  intro z2 hz2
  have eq2 : z2=t.s2 := Option.some.inj (hz2.symm.trans t.h2)
  subst z2
  rw [Safety.traceSafeList_append]
  refine ⟨candidate3_safe M 386199 (by decide) bounds  h3 t.s2,?_⟩
  intro z3 hz3
  have eq3 : z3=t.s3 := Option.some.inj (hz3.symm.trans t.h3)
  subst z3
  rw [Safety.traceSafeList_append]
  refine ⟨candidate4_safe M 386199 (by decide) bounds h3 h4 t.s3,?_⟩
  intro z4 hz4
  have eq4 : z4=t.s4 := Option.some.inj (hz4.symm.trans t.h4)
  subst z4
  rw [Safety.traceSafeList_append]
  refine ⟨candidate5_safe M 386199 (by decide) bounds h2 hx h5 t.s4,?_⟩
  intro z5 hz5
  have eq5 : z5=t.s5 := Option.some.inj (hz5.symm.trans t.h5)
  subst z5
  rw [Safety.traceSafeList_append]
  refine ⟨candidate6_safe M 386199 (by decide) bounds h4 h5 h2 h6 t.s5,?_⟩
  intro z6 hz6
  have eq6 : z6=t.s6 := Option.some.inj (hz6.symm.trans t.h6)
  subst z6
  exact candidate7_safe M 386199 (by decide) bounds h6 h7 t.s6

#axiomsClean original0_safe

#axiomsClean original1_safe

#axiomsClean original2_safe

#axiomsClean original3_safe

#axiomsClean original_trace_safe

#axiomsClean candidate0_safe

#axiomsClean candidate1_safe

#axiomsClean candidate2_safe

#axiomsClean candidate3_safe

#axiomsClean candidate4_safe

#axiomsClean candidate5_safe

#axiomsClean candidate6_safe

#axiomsClean candidate7_safe

#axiomsClean candidate_trace_safe

end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
open VeriTile Triton
open VeriTile Triton FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def source (candidate : Bool) : ComputeKernel := if candidate then candidateSource else originalSource
abbrev io (α : Type) := VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io α
abbrev admissible {α : Type} := @VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.admissible α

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
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "input0"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
  · intro o j active
    fin_cases o
    change TileIndex [386199] at j
    change TileShape.linearIndex [386199] j < witnessBounds "out"
    simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
    simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
  · intro k j active
    fin_cases k
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vlerp"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "vlerp_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vmul"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vsub"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vfma"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vsub_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vneg"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vsub_2"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt
    · change TileIndex [386199] at j
      change TileShape.linearIndex [386199] j < witnessBounds "candidate_vfma_1"
      simp only [TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero]
      simpa [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core] using j.1.isLt

theorem witness_input_cells : (io Carrier).InputCells witnessVals witnessState := by
  intro i j active
  fin_cases i <;> rfl

theorem output_distinct : Cell.mk .real originalResult ≠ Cell.mk .real candidateResult := by
  intro equal
  have words := congrArg (fun c => Cell.read .real c) equal
  simp only [Cell.read_same] at words
  exact distinct words

theorem witness_safe (rest : Algebra Carrier) (candidate : Bool) :
    ScheduleSafe witnessBounds [{kernel := source candidate,backend := model rest,pids := fun _ => 0}] witnessState := by
  rw [scheduleSafe_singleton]
  cases candidate
  · exact original_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) _ (originalTrace rest _)
  · exact candidate_trace_safe rest witnessBounds (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) (by simp [witnessBounds,io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core]) _ (candidateTrace rest _)

theorem witness_outputs (rest : Algebra Carrier) :
    ∃ left right,
    runSchedule [{kernel := source Bool.false,backend := model rest,pids := fun _ => 0}] witnessState = some left ∧
    runSchedule [{kernel := source Bool.true,backend := model rest,pids := fun _ => 0}] witnessState = some right ∧
    left.mem "out" 0 = Cell.mk .real originalResult ∧ right.mem "out" 0 = Cell.mk .real candidateResult := by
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
  refine ⟨left.s3,right.s7,?_,?_,original_trace_output rest seed params data left,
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
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph

namespace VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph
open VeriTile Triton FP.Structural
open VeriTile.Bench.BugDetection.ben_embedding_onehot.SourceGraph.Observation (of_equiv observe)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
open scoped VeriTile.Spec

/-- All parameters are FP32 positive zero and all data inputs are FP32 one.
The unchanged original lerp graph writes word 0x3dc7ae18; the candidate graph,
including its computed complement and explicit FMAs, writes 0x3dc7ae16.
Both complete source executions are safe and successful under the displayed
strict software profile. This distinguishes the stored words, without claiming
that a two-gates numerical admission or native backend has been refuted. -/
refutation inequivalent (rest : Algebra Carrier) (domain : FP.Guarded.Domain Carrier)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline rest Bool.false (fun _ => True) domain ≡[R]
      pipeline rest Bool.true (fun _ => True) domain := by
  intro equivalent
  obtain ⟨left,right,leftRun,rightRun,leftCell,rightCell⟩ := witness_outputs rest
  have observation := of_equiv (pipeline rest Bool.false (fun _ => True) domain)
    (pipeline rest Bool.true (fun _ => True) domain) R equivalent witnessVals
    ⟨witness_admissible,trivial⟩ witnessBounds witness_in_bounds witnessState witness_input_cells
  change observe (pipeline rest Bool.false (fun _ => True) domain) witnessVals witnessState =
    observe (pipeline rest Bool.true (fun _ => True) domain) witnessVals witnessState at observation
  simp only [observe,pipeline,leftRun,rightRun,Option.map_some] at observation
  have lane := congrFun (congrFun (Option.some.inj observation) (⟨0,by decide⟩ : Fin 1))
    ((⟨0,by decide⟩ : Fin 386199),PUnit.unit)
  simp only [io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.FP.io,VeriTile.Bench.PretrainKernels.local_muon_momentum_update.IO.core,if_pos trivial,TileShape.linearIndex,TileShape.product,Nat.mul_one,Nat.add_zero,
    List.getElem_cons_zero,Nat.zero_mul,Nat.zero_add] at lane
  change some (mapCell id (left.mem "out" 0)) = some (mapCell id (right.mem "out" 0)) at lane
  have cells := Option.some.inj lane
  rw [leftCell,rightCell] at cells
  simp only [mapCell,mapValue,id_eq] at cells
  exact output_distinct cells

#axiomsClean inequivalent
end
end VeriTile.Bench.PretrainKernels.local_muon_momentum_update.SourceGraph