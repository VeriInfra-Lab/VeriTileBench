import bench.pretrain_kernels.tasks.local_rmsnorm_dx.Proofs.FP.LiteralProfile
import bench.support.FP.PointwiseScratch
import VeriTile.Triton.Float.ScalarBackend
import bench.pretrain_kernels.tasks.local_qknorm_dx.Contract

/-! Complete execution equivalence of the unchanged pointwise memory graph.
Each source stage is copied verbatim. The source decomposition, every read
address, complete output and finite exterior frame are proved in Lean. -/
namespace VeriTile.Bench.PretrainKernels.local_qknorm_dx.SourceGraph
open VeriTile Triton
open FP.Structural FP.PointwiseScratch FP.DenseRoundtrip
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral

abbrev epsilon := VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral.epsilon
abbrev epsilonBits := VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral.epsilonBits
abbrev model {α : Type} (M : Algebra α) := VeriTile.Bench.PretrainKernels.Shared.EpsilonLiteral.model M

def source (candidate : Bool) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let input0_ptr : RegionName := "input0"
  let input1_ptr : RegionName := "input1"
  let out_ptr : RegionName := "out"
  let vto_copy_ptr : RegionName := if candidate then "candidate_vto_copy" else "vto_copy"
  let vpow_1_ptr : RegionName := if candidate then "candidate_vpow_1" else "vpow_1"
  let vmean_ptr : RegionName := if candidate then "candidate_vmean" else "vmean"
  let vadd_ptr : RegionName := if candidate then "candidate_vadd" else "vadd"
  let vrsqrt_ptr : RegionName := if candidate then "candidate_vrsqrt" else "vrsqrt"
  let vto_copy_2_ptr : RegionName := if candidate then "candidate_vto_copy_2" else "vto_copy_2"
  let vmul_2_ptr : RegionName := if candidate then "candidate_vmul_2" else "vmul_2"
  let vmul_3_ptr : RegionName := if candidate then "candidate_vmul_3" else "vmul_3"
  let vmul_4_ptr : RegionName := if candidate then "candidate_vmul_4" else "vmul_4"
  let vsum_1_ptr : RegionName := if candidate then "candidate_vsum_1" else "vsum_1"
  let vpow_2_ptr : RegionName := if candidate then "candidate_vpow_2" else "vpow_2"
  let vmul_5_ptr : RegionName := if candidate then "candidate_vmul_5" else "vmul_5"
  let vmul_6_ptr : RegionName := if candidate then "candidate_vmul_6" else "vmul_6"
  let vdiv_ptr : RegionName := if candidate then "candidate_vdiv" else "vdiv"
  let vpow_3_ptr : RegionName := if candidate then "candidate_vpow_3" else "vpow_3"
  let vmul_7_ptr : RegionName := if candidate then "candidate_vmul_7" else "vmul_7"
  let vmul_8_ptr : RegionName := if candidate then "candidate_vmul_8" else "vmul_8"
  let vadd_1_ptr : RegionName := if candidate then "candidate_vadd_1" else "vadd_1"
  let vto_copy_3_ptr : RegionName := if candidate then "candidate_vto_copy_3" else "vto_copy_3"
  triton {
    r0_z = tl.arange($(524288))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(262144)) % $(2)) * $(262144)) + (((r0_z / $(2048)) % $(128)) * $(2048)) + (((r0_z / $(128)) % $(16)) * $(128)) + (r0_z % $(128))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(524288)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
    r1_z = tl.arange($(524288))
    r1_value = ((tl.load($(vto_copy_ptr) + ((((r1_z / $(262144)) % $(2)) * $(262144)) + (((r1_z / $(2048)) % $(128)) * $(2048)) + (((r1_z / $(128)) % $(16)) * $(128)) + (r1_z % $(128))), dtype=tl.float32)) * (tl.load($(vto_copy_ptr) + ((((r1_z / $(262144)) % $(2)) * $(262144)) + (((r1_z / $(2048)) % $(128)) * $(2048)) + (((r1_z / $(128)) % $(16)) * $(128)) + (r1_z % $(128))), dtype=tl.float32)))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(524288)])
    tl.store($(vpow_1_ptr) + r1_z, r1_value)
    r2_z = tl.arange($(4096))
    r2_lane = tl.arange($(128))
    r2_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r2_z[:, None] / $(2048)) % $(2)) * $(262144)) + (((r2_z[:, None] / $(16)) % $(128)) * $(2048)) + ((r2_z[:, None] % $(16)) * $(128)) + r2_lane[None, :]), dtype=tl.float32), axis=1) / 128.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(4096)])
    tl.store($(vmean_ptr) + r2_z, r2_value)
    r3_z = tl.arange($(4096))
    r3_value = (tl.load($(vmean_ptr) + ((((r3_z / $(2048)) % $(2)) * $(2048)) + (((r3_z / $(16)) % $(128)) * $(16)) + (r3_z % $(16))), dtype=tl.float32) + $(epsilon candidate))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(4096)])
    tl.store($(vadd_ptr) + r3_z, r3_value)
    r4_z = tl.arange($(4096))
    r4_value = tl.rsqrt(tl.load($(vadd_ptr) + ((((r4_z / $(2048)) % $(2)) * $(2048)) + (((r4_z / $(16)) % $(128)) * $(16)) + (r4_z % $(16))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(4096)])
    tl.store($(vrsqrt_ptr) + r4_z, r4_value)
    r5_z = tl.arange($(524288))
    r5_value = tl.load($(input1_ptr) + ((((r5_z / $(262144)) % $(2)) * $(262144)) + (((r5_z / $(2048)) % $(128)) * $(2048)) + (((r5_z / $(128)) % $(16)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(524288)])
    tl.store($(vto_copy_2_ptr) + r5_z, r5_value)
    r6_z = tl.arange($(524288))
    r6_value = (tl.load($(vto_copy_2_ptr) + ((((r6_z / $(262144)) % $(2)) * $(262144)) + (((r6_z / $(2048)) % $(128)) * $(2048)) + (((r6_z / $(128)) % $(16)) * $(128)) + (r6_z % $(128))), dtype=tl.float32) * tl.cast(tl.load($(parameter0_ptr) + (r6_z % $(128)), dtype=tl.bfloat16), tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(524288)])
    tl.store($(vmul_2_ptr) + r6_z, r6_value)
    r7_z = tl.arange($(524288))
    r7_value = (tl.load($(vmul_2_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.float32) * tl.load($(vto_copy_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(524288)])
    tl.store($(vmul_3_ptr) + r7_z, r7_value)
    r8_z = tl.arange($(524288))
    r8_value = (tl.load($(vmul_2_ptr) + ((((r8_z / $(262144)) % $(2)) * $(262144)) + (((r8_z / $(2048)) % $(128)) * $(2048)) + (((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r8_z / $(262144)) % $(2)) * $(2048)) + (((r8_z / $(2048)) % $(128)) * $(16)) + ((r8_z / $(128)) % $(16))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(524288)])
    tl.store($(vmul_4_ptr) + r8_z, r8_value)
    r9_z = tl.arange($(4096))
    r9_lane = tl.arange($(128))
    r9_value = tl.sum(tl.load($(vmul_3_ptr) + ((((r9_z[:, None] / $(2048)) % $(2)) * $(262144)) + (((r9_z[:, None] / $(16)) % $(128)) * $(2048)) + ((r9_z[:, None] % $(16)) * $(128)) + r9_lane[None, :]), dtype=tl.float32), axis=1)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(4096)])
    tl.store($(vsum_1_ptr) + r9_z, r9_value)
    r10_z = tl.arange($(4096))
    r10_value = ((tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(4096)])
    tl.store($(vpow_2_ptr) + r10_z, r10_value)
    r11_z = tl.arange($(4096))
    r11_value = (tl.load($(vsum_1_ptr) + ((((r11_z / $(2048)) % $(2)) * $(2048)) + (((r11_z / $(16)) % $(128)) * $(16)) + (r11_z % $(16))), dtype=tl.float32) * -0.5)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(4096)])
    tl.store($(vmul_5_ptr) + r11_z, r11_value)
    r12_z = tl.arange($(4096))
    r12_value = (tl.load($(vmul_5_ptr) + ((((r12_z / $(2048)) % $(2)) * $(2048)) + (((r12_z / $(16)) % $(128)) * $(16)) + (r12_z % $(16))), dtype=tl.float32) * tl.load($(vpow_2_ptr) + ((((r12_z / $(2048)) % $(2)) * $(2048)) + (((r12_z / $(16)) % $(128)) * $(16)) + (r12_z % $(16))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(4096)])
    tl.store($(vmul_6_ptr) + r12_z, r12_value)
    r13_z = tl.arange($(524288))
    r13_value = (tl.load($(vmul_6_ptr) + ((((r13_z / $(262144)) % $(2)) * $(2048)) + (((r13_z / $(2048)) % $(128)) * $(16)) + ((r13_z / $(128)) % $(16))), dtype=tl.float32) / 128.0)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(524288)])
    tl.store($(vdiv_ptr) + r13_z, r13_value)
    r14_z = tl.arange($(524288))
    r14_value = ((tl.load($(vto_copy_ptr) + ((((r14_z / $(262144)) % $(2)) * $(262144)) + (((r14_z / $(2048)) % $(128)) * $(2048)) + (((r14_z / $(128)) % $(16)) * $(128)) + (r14_z % $(128))), dtype=tl.float32)))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(524288)])
    tl.store($(vpow_3_ptr) + r14_z, r14_value)
    r15_z = tl.arange($(524288))
    r15_value = (tl.load($(vpow_3_ptr) + ((((r15_z / $(262144)) % $(2)) * $(262144)) + (((r15_z / $(2048)) % $(128)) * $(2048)) + (((r15_z / $(128)) % $(16)) * $(128)) + (r15_z % $(128))), dtype=tl.float32) * 2.0)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(524288)])
    tl.store($(vmul_7_ptr) + r15_z, r15_value)
    r16_z = tl.arange($(524288))
    r16_value = (tl.load($(vdiv_ptr) + ((((r16_z / $(262144)) % $(2)) * $(262144)) + (((r16_z / $(2048)) % $(128)) * $(2048)) + (((r16_z / $(128)) % $(16)) * $(128)) + (r16_z % $(128))), dtype=tl.float32) * tl.load($(vmul_7_ptr) + ((((r16_z / $(262144)) % $(2)) * $(262144)) + (((r16_z / $(2048)) % $(128)) * $(2048)) + (((r16_z / $(128)) % $(16)) * $(128)) + (r16_z % $(128))), dtype=tl.float32))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(524288)])
    tl.store($(vmul_8_ptr) + r16_z, r16_value)
    r17_z = tl.arange($(524288))
    r17_value = (tl.load($(vmul_4_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(2048)) % $(128)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.float32) + tl.load($(vmul_8_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(2048)) % $(128)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.float32))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(524288)])
    tl.store($(vadd_1_ptr) + r17_z, r17_value)
    r18_z = tl.arange($(524288))
    r18_value = tl.load($(vadd_1_ptr) + ((((r18_z / $(262144)) % $(2)) * $(262144)) + (((r18_z / $(2048)) % $(128)) * $(2048)) + (((r18_z / $(128)) % $(16)) * $(128)) + (r18_z % $(128))), dtype=tl.float32)
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(524288)])
    tl.store($(vto_copy_3_ptr) + r18_z, r18_value)
    z = tl.arange($(524288))
    value = tl.load($(vto_copy_3_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (((z / $(128)) % $(16)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(524288)])
    tl.store($(out_ptr) + z, value)
  }

def stage0 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let input0_ptr : RegionName := "input0"
  let vto_copy_ptr : RegionName := if candidate then "candidate_vto_copy" else "vto_copy"
  triton {
    r0_z = tl.arange($(n))
    r0_value = tl.load($(input0_ptr) + ((((r0_z / $(262144)) % $(2)) * $(262144)) + (((r0_z / $(2048)) % $(128)) * $(2048)) + (((r0_z / $(128)) % $(16)) * $(128)) + (r0_z % $(128))), dtype=tl.bfloat16)
    r0_value = r0_value.to(tl.float32)
    r0_value = tl.broadcast_to(r0_value, [$(n)])
    tl.store($(vto_copy_ptr) + r0_z, r0_value)
  }

def stage0Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage0 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage0, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage1 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := if candidate then "candidate_vto_copy" else "vto_copy"
  let vpow_1_ptr : RegionName := if candidate then "candidate_vpow_1" else "vpow_1"
  triton {
    r1_z = tl.arange($(n))
    r1_value = ((tl.load($(vto_copy_ptr) + ((((r1_z / $(262144)) % $(2)) * $(262144)) + (((r1_z / $(2048)) % $(128)) * $(2048)) + (((r1_z / $(128)) % $(16)) * $(128)) + (r1_z % $(128))), dtype=tl.float32)) * (tl.load($(vto_copy_ptr) + ((((r1_z / $(262144)) % $(2)) * $(262144)) + (((r1_z / $(2048)) % $(128)) * $(2048)) + (((r1_z / $(128)) % $(16)) * $(128)) + (r1_z % $(128))), dtype=tl.float32)))
    r1_value = r1_value.to(tl.float32)
    r1_value = tl.broadcast_to(r1_value, [$(n)])
    tl.store($(vpow_1_ptr) + r1_z, r1_value)
  }

def stage1Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage1 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage1, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage2 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vpow_1_ptr : RegionName := if candidate then "candidate_vpow_1" else "vpow_1"
  let vmean_ptr : RegionName := if candidate then "candidate_vmean" else "vmean"
  triton {
    r2_z = tl.arange($(n))
    r2_lane = tl.arange($(128))
    r2_value = (tl.sum(tl.load($(vpow_1_ptr) + ((((r2_z[:, None] / $(2048)) % $(2)) * $(262144)) + (((r2_z[:, None] / $(16)) % $(128)) * $(2048)) + ((r2_z[:, None] % $(16)) * $(128)) + r2_lane[None, :]), dtype=tl.float32), axis=1) / 128.0)
    r2_value = r2_value.to(tl.float32)
    r2_value = tl.broadcast_to(r2_value, [$(n)])
    tl.store($(vmean_ptr) + r2_z, r2_value)
  }

def stage2Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage2 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage2, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage3 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vmean_ptr : RegionName := if candidate then "candidate_vmean" else "vmean"
  let vadd_ptr : RegionName := if candidate then "candidate_vadd" else "vadd"
  triton {
    r3_z = tl.arange($(n))
    r3_value = (tl.load($(vmean_ptr) + ((((r3_z / $(2048)) % $(2)) * $(2048)) + (((r3_z / $(16)) % $(128)) * $(16)) + (r3_z % $(16))), dtype=tl.float32) + $(epsilon candidate))
    r3_value = r3_value.to(tl.float32)
    r3_value = tl.broadcast_to(r3_value, [$(n)])
    tl.store($(vadd_ptr) + r3_z, r3_value)
  }

def stage3Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage3 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage3, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage4 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vadd_ptr : RegionName := if candidate then "candidate_vadd" else "vadd"
  let vrsqrt_ptr : RegionName := if candidate then "candidate_vrsqrt" else "vrsqrt"
  triton {
    r4_z = tl.arange($(n))
    r4_value = tl.rsqrt(tl.load($(vadd_ptr) + ((((r4_z / $(2048)) % $(2)) * $(2048)) + (((r4_z / $(16)) % $(128)) * $(16)) + (r4_z % $(16))), dtype=tl.float32))
    r4_value = r4_value.to(tl.float32)
    r4_value = tl.broadcast_to(r4_value, [$(n)])
    tl.store($(vrsqrt_ptr) + r4_z, r4_value)
  }

def stage4Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage4 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage4, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage5 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let input1_ptr : RegionName := "input1"
  let vto_copy_2_ptr : RegionName := if candidate then "candidate_vto_copy_2" else "vto_copy_2"
  triton {
    r5_z = tl.arange($(n))
    r5_value = tl.load($(input1_ptr) + ((((r5_z / $(262144)) % $(2)) * $(262144)) + (((r5_z / $(2048)) % $(128)) * $(2048)) + (((r5_z / $(128)) % $(16)) * $(128)) + (r5_z % $(128))), dtype=tl.bfloat16)
    r5_value = r5_value.to(tl.float32)
    r5_value = tl.broadcast_to(r5_value, [$(n)])
    tl.store($(vto_copy_2_ptr) + r5_z, r5_value)
  }

def stage5Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage5 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage5, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage6 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let parameter0_ptr : RegionName := "parameter0"
  let vto_copy_2_ptr : RegionName := if candidate then "candidate_vto_copy_2" else "vto_copy_2"
  let vmul_2_ptr : RegionName := if candidate then "candidate_vmul_2" else "vmul_2"
  triton {
    r6_z = tl.arange($(n))
    r6_value = (tl.load($(vto_copy_2_ptr) + ((((r6_z / $(262144)) % $(2)) * $(262144)) + (((r6_z / $(2048)) % $(128)) * $(2048)) + (((r6_z / $(128)) % $(16)) * $(128)) + (r6_z % $(128))), dtype=tl.float32) * tl.cast(tl.load($(parameter0_ptr) + (r6_z % $(128)), dtype=tl.bfloat16), tl.float32))
    r6_value = r6_value.to(tl.float32)
    r6_value = tl.broadcast_to(r6_value, [$(n)])
    tl.store($(vmul_2_ptr) + r6_z, r6_value)
  }

def stage6Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage6 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage6, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage7 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := if candidate then "candidate_vto_copy" else "vto_copy"
  let vmul_2_ptr : RegionName := if candidate then "candidate_vmul_2" else "vmul_2"
  let vmul_3_ptr : RegionName := if candidate then "candidate_vmul_3" else "vmul_3"
  triton {
    r7_z = tl.arange($(n))
    r7_value = (tl.load($(vmul_2_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.float32) * tl.load($(vto_copy_ptr) + ((((r7_z / $(262144)) % $(2)) * $(262144)) + (((r7_z / $(2048)) % $(128)) * $(2048)) + (((r7_z / $(128)) % $(16)) * $(128)) + (r7_z % $(128))), dtype=tl.float32))
    r7_value = r7_value.to(tl.float32)
    r7_value = tl.broadcast_to(r7_value, [$(n)])
    tl.store($(vmul_3_ptr) + r7_z, r7_value)
  }

def stage7Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage7 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage7, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage8 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := if candidate then "candidate_vrsqrt" else "vrsqrt"
  let vmul_2_ptr : RegionName := if candidate then "candidate_vmul_2" else "vmul_2"
  let vmul_4_ptr : RegionName := if candidate then "candidate_vmul_4" else "vmul_4"
  triton {
    r8_z = tl.arange($(n))
    r8_value = (tl.load($(vmul_2_ptr) + ((((r8_z / $(262144)) % $(2)) * $(262144)) + (((r8_z / $(2048)) % $(128)) * $(2048)) + (((r8_z / $(128)) % $(16)) * $(128)) + (r8_z % $(128))), dtype=tl.float32) * tl.load($(vrsqrt_ptr) + ((((r8_z / $(262144)) % $(2)) * $(2048)) + (((r8_z / $(2048)) % $(128)) * $(16)) + ((r8_z / $(128)) % $(16))), dtype=tl.float32))
    r8_value = r8_value.to(tl.float32)
    r8_value = tl.broadcast_to(r8_value, [$(n)])
    tl.store($(vmul_4_ptr) + r8_z, r8_value)
  }

def stage8Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage8 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage8, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage9 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vmul_3_ptr : RegionName := if candidate then "candidate_vmul_3" else "vmul_3"
  let vsum_1_ptr : RegionName := if candidate then "candidate_vsum_1" else "vsum_1"
  triton {
    r9_z = tl.arange($(n))
    r9_lane = tl.arange($(128))
    r9_value = tl.sum(tl.load($(vmul_3_ptr) + ((((r9_z[:, None] / $(2048)) % $(2)) * $(262144)) + (((r9_z[:, None] / $(16)) % $(128)) * $(2048)) + ((r9_z[:, None] % $(16)) * $(128)) + r9_lane[None, :]), dtype=tl.float32), axis=1)
    r9_value = r9_value.to(tl.float32)
    r9_value = tl.broadcast_to(r9_value, [$(n)])
    tl.store($(vsum_1_ptr) + r9_z, r9_value)
  }

def stage9Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage9 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage9, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage10 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vrsqrt_ptr : RegionName := if candidate then "candidate_vrsqrt" else "vrsqrt"
  let vpow_2_ptr : RegionName := if candidate then "candidate_vpow_2" else "vpow_2"
  triton {
    r10_z = tl.arange($(n))
    r10_value = ((tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)) * (tl.load($(vrsqrt_ptr) + ((((r10_z / $(2048)) % $(2)) * $(2048)) + (((r10_z / $(16)) % $(128)) * $(16)) + (r10_z % $(16))), dtype=tl.float32)))
    r10_value = r10_value.to(tl.float32)
    r10_value = tl.broadcast_to(r10_value, [$(n)])
    tl.store($(vpow_2_ptr) + r10_z, r10_value)
  }

def stage10Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage10 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage10, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage11 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vsum_1_ptr : RegionName := if candidate then "candidate_vsum_1" else "vsum_1"
  let vmul_5_ptr : RegionName := if candidate then "candidate_vmul_5" else "vmul_5"
  triton {
    r11_z = tl.arange($(n))
    r11_value = (tl.load($(vsum_1_ptr) + ((((r11_z / $(2048)) % $(2)) * $(2048)) + (((r11_z / $(16)) % $(128)) * $(16)) + (r11_z % $(16))), dtype=tl.float32) * -0.5)
    r11_value = r11_value.to(tl.float32)
    r11_value = tl.broadcast_to(r11_value, [$(n)])
    tl.store($(vmul_5_ptr) + r11_z, r11_value)
  }

def stage11Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage11 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage11, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage12 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vpow_2_ptr : RegionName := if candidate then "candidate_vpow_2" else "vpow_2"
  let vmul_5_ptr : RegionName := if candidate then "candidate_vmul_5" else "vmul_5"
  let vmul_6_ptr : RegionName := if candidate then "candidate_vmul_6" else "vmul_6"
  triton {
    r12_z = tl.arange($(n))
    r12_value = (tl.load($(vmul_5_ptr) + ((((r12_z / $(2048)) % $(2)) * $(2048)) + (((r12_z / $(16)) % $(128)) * $(16)) + (r12_z % $(16))), dtype=tl.float32) * tl.load($(vpow_2_ptr) + ((((r12_z / $(2048)) % $(2)) * $(2048)) + (((r12_z / $(16)) % $(128)) * $(16)) + (r12_z % $(16))), dtype=tl.float32))
    r12_value = r12_value.to(tl.float32)
    r12_value = tl.broadcast_to(r12_value, [$(n)])
    tl.store($(vmul_6_ptr) + r12_z, r12_value)
  }

def stage12Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage12 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage12, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage13 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vmul_6_ptr : RegionName := if candidate then "candidate_vmul_6" else "vmul_6"
  let vdiv_ptr : RegionName := if candidate then "candidate_vdiv" else "vdiv"
  triton {
    r13_z = tl.arange($(n))
    r13_value = (tl.load($(vmul_6_ptr) + ((((r13_z / $(262144)) % $(2)) * $(2048)) + (((r13_z / $(2048)) % $(128)) * $(16)) + ((r13_z / $(128)) % $(16))), dtype=tl.float32) / 128.0)
    r13_value = r13_value.to(tl.float32)
    r13_value = tl.broadcast_to(r13_value, [$(n)])
    tl.store($(vdiv_ptr) + r13_z, r13_value)
  }

def stage13Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage13 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage13, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage14 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vto_copy_ptr : RegionName := if candidate then "candidate_vto_copy" else "vto_copy"
  let vpow_3_ptr : RegionName := if candidate then "candidate_vpow_3" else "vpow_3"
  triton {
    r14_z = tl.arange($(n))
    r14_value = ((tl.load($(vto_copy_ptr) + ((((r14_z / $(262144)) % $(2)) * $(262144)) + (((r14_z / $(2048)) % $(128)) * $(2048)) + (((r14_z / $(128)) % $(16)) * $(128)) + (r14_z % $(128))), dtype=tl.float32)))
    r14_value = r14_value.to(tl.float32)
    r14_value = tl.broadcast_to(r14_value, [$(n)])
    tl.store($(vpow_3_ptr) + r14_z, r14_value)
  }

def stage14Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage14 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage14, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage15 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vpow_3_ptr : RegionName := if candidate then "candidate_vpow_3" else "vpow_3"
  let vmul_7_ptr : RegionName := if candidate then "candidate_vmul_7" else "vmul_7"
  triton {
    r15_z = tl.arange($(n))
    r15_value = (tl.load($(vpow_3_ptr) + ((((r15_z / $(262144)) % $(2)) * $(262144)) + (((r15_z / $(2048)) % $(128)) * $(2048)) + (((r15_z / $(128)) % $(16)) * $(128)) + (r15_z % $(128))), dtype=tl.float32) * 2.0)
    r15_value = r15_value.to(tl.float32)
    r15_value = tl.broadcast_to(r15_value, [$(n)])
    tl.store($(vmul_7_ptr) + r15_z, r15_value)
  }

def stage15Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage15 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage15, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage16 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vdiv_ptr : RegionName := if candidate then "candidate_vdiv" else "vdiv"
  let vmul_7_ptr : RegionName := if candidate then "candidate_vmul_7" else "vmul_7"
  let vmul_8_ptr : RegionName := if candidate then "candidate_vmul_8" else "vmul_8"
  triton {
    r16_z = tl.arange($(n))
    r16_value = (tl.load($(vdiv_ptr) + ((((r16_z / $(262144)) % $(2)) * $(262144)) + (((r16_z / $(2048)) % $(128)) * $(2048)) + (((r16_z / $(128)) % $(16)) * $(128)) + (r16_z % $(128))), dtype=tl.float32) * tl.load($(vmul_7_ptr) + ((((r16_z / $(262144)) % $(2)) * $(262144)) + (((r16_z / $(2048)) % $(128)) * $(2048)) + (((r16_z / $(128)) % $(16)) * $(128)) + (r16_z % $(128))), dtype=tl.float32))
    r16_value = r16_value.to(tl.float32)
    r16_value = tl.broadcast_to(r16_value, [$(n)])
    tl.store($(vmul_8_ptr) + r16_z, r16_value)
  }

def stage16Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage16 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage16, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage17 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vmul_4_ptr : RegionName := if candidate then "candidate_vmul_4" else "vmul_4"
  let vmul_8_ptr : RegionName := if candidate then "candidate_vmul_8" else "vmul_8"
  let vadd_1_ptr : RegionName := if candidate then "candidate_vadd_1" else "vadd_1"
  triton {
    r17_z = tl.arange($(n))
    r17_value = (tl.load($(vmul_4_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(2048)) % $(128)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.float32) + tl.load($(vmul_8_ptr) + ((((r17_z / $(262144)) % $(2)) * $(262144)) + (((r17_z / $(2048)) % $(128)) * $(2048)) + (((r17_z / $(128)) % $(16)) * $(128)) + (r17_z % $(128))), dtype=tl.float32))
    r17_value = r17_value.to(tl.float32)
    r17_value = tl.broadcast_to(r17_value, [$(n)])
    tl.store($(vadd_1_ptr) + r17_z, r17_value)
  }

def stage17Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage17 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage17, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage18 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let vadd_1_ptr : RegionName := if candidate then "candidate_vadd_1" else "vadd_1"
  let vto_copy_3_ptr : RegionName := if candidate then "candidate_vto_copy_3" else "vto_copy_3"
  triton {
    r18_z = tl.arange($(n))
    r18_value = tl.load($(vadd_1_ptr) + ((((r18_z / $(262144)) % $(2)) * $(262144)) + (((r18_z / $(2048)) % $(128)) * $(2048)) + (((r18_z / $(128)) % $(16)) * $(128)) + (r18_z % $(128))), dtype=tl.float32)
    r18_value = r18_value.to(tl.bfloat16)
    r18_value = tl.broadcast_to(r18_value, [$(n)])
    tl.store($(vto_copy_3_ptr) + r18_z, r18_value)
  }

def stage18Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage18 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage18, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

def stage19 (candidate : Bool) (n : Nat) : ComputeKernel :=
  let out_ptr : RegionName := "out"
  let vto_copy_3_ptr : RegionName := if candidate then "candidate_vto_copy_3" else "vto_copy_3"
  triton {
    z = tl.arange($(n))
    value = tl.load($(vto_copy_3_ptr) + ((((z / $(262144)) % $(2)) * $(262144)) + (((z / $(2048)) % $(128)) * $(2048)) + (((z / $(128)) % $(16)) * $(128)) + (z % $(128))), dtype=tl.bfloat16)
    value = tl.broadcast_to(value, [$(n)])
    tl.store($(out_ptr) + z, value)
  }

def stage19Execution {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (s : State α) :
    {t : State α // run (model M) (stage19 candidate n).surfaceBody s = some t} := by
  refine ⟨?_, ?_⟩
  swap
  simp [stage19, ComputeKernel.surfaceBody, run, step, evalExpr,
    evalComputeOp, evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, store, Region.cast,
    ComputeDType.eraseDType, Broadcast.leftIndex, Broadcast.rightIndex,
    Option.bind, State.scatter_regs]
  rfl

/-- Every complete source statement occurs in the decomposition. -/
theorem source_stages (candidate : Bool) :
    (source candidate).surfaceBody =
      (stage0 candidate 524288).surfaceBody ++ ((stage1 candidate 524288).surfaceBody ++ ((stage2 candidate 4096).surfaceBody ++ ((stage3 candidate 4096).surfaceBody ++ ((stage4 candidate 4096).surfaceBody ++ ((stage5 candidate 524288).surfaceBody ++ ((stage6 candidate 524288).surfaceBody ++ ((stage7 candidate 524288).surfaceBody ++ ((stage8 candidate 524288).surfaceBody ++ ((stage9 candidate 4096).surfaceBody ++ ((stage10 candidate 4096).surfaceBody ++ ((stage11 candidate 4096).surfaceBody ++ ((stage12 candidate 4096).surfaceBody ++ ((stage13 candidate 524288).surfaceBody ++ ((stage14 candidate 524288).surfaceBody ++ ((stage15 candidate 524288).surfaceBody ++ ((stage16 candidate 524288).surfaceBody ++ ((stage17 candidate 524288).surfaceBody ++ ((stage18 candidate 524288).surfaceBody ++ ((stage19 candidate 524288).surfaceBody))))))))))))))))))) := by rfl

theorem read_bound_0_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_1_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_2_0 (n : Nat) (bounded : n ≤ 4096) (i : TileIndex [n,128]) : ((((i.1.val / 2048) % 2) * 262144) + (((i.1.val / 16) % 128) * 2048) + ((i.1.val % 16) * 128) + i.2.1.val) < 524288 := by
  have hi := i.1.isLt
  have hj := i.2.1.isLt
  omega

theorem read_bound_3_0 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_4_0 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_5_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_6_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_6_1 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : (i.val % 128) < 128 := by
  have hi := i.isLt
  omega

theorem read_bound_7_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_7_1 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_8_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_8_1 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_9_0 (n : Nat) (bounded : n ≤ 4096) (i : TileIndex [n,128]) : ((((i.1.val / 2048) % 2) * 262144) + (((i.1.val / 16) % 128) * 2048) + ((i.1.val % 16) * 128) + i.2.1.val) < 524288 := by
  have hi := i.1.isLt
  have hj := i.2.1.isLt
  omega

theorem read_bound_10_0 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_11_0 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_12_0 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_12_1 (n : Nat) (bounded : n ≤ 4096) (i : Fin n) : ((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_13_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16)) < 4096 := by
  have hi := i.isLt
  omega

theorem read_bound_14_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_15_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_16_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_16_1 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_17_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_17_1 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_18_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem read_bound_19_0 (n : Nat) (bounded : n ≤ 524288) (i : Fin n) : ((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128)) < 524288 := by
  have hi := i.isLt
  omega

theorem stage0_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vto_copy" else "vto_copy") ∨ n ≤ offset) :
    (stage0Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage0Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage1_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vpow_1" else "vpow_1") ∨ n ≤ offset) :
    (stage1Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage1Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage2_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmean" else "vmean") ∨ n ≤ offset) :
    (stage2Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage2Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage3_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vadd" else "vadd") ∨ n ≤ offset) :
    (stage3Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage3Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage4_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vrsqrt" else "vrsqrt") ∨ n ≤ offset) :
    (stage4Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage4Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage5_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vto_copy_2" else "vto_copy_2") ∨ n ≤ offset) :
    (stage5Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage5Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage6_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_2" else "vmul_2") ∨ n ≤ offset) :
    (stage6Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage6Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage7_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_3" else "vmul_3") ∨ n ≤ offset) :
    (stage7Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage7Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage8_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_4" else "vmul_4") ∨ n ≤ offset) :
    (stage8Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage8Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage9_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vsum_1" else "vsum_1") ∨ n ≤ offset) :
    (stage9Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage9Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage10_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vpow_2" else "vpow_2") ∨ n ≤ offset) :
    (stage10Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage10Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage11_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_5" else "vmul_5") ∨ n ≤ offset) :
    (stage11Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage11Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage12_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_6" else "vmul_6") ∨ n ≤ offset) :
    (stage12Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage12Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage13_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vdiv" else "vdiv") ∨ n ≤ offset) :
    (stage13Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage13Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage14_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vpow_3" else "vpow_3") ∨ n ≤ offset) :
    (stage14Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage14Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage15_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_7" else "vmul_7") ∨ n ≤ offset) :
    (stage15Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage15Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage16_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vmul_8" else "vmul_8") ∨ n ≤ offset) :
    (stage16Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage16Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage17_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vadd_1" else "vadd_1") ∨ n ≤ offset) :
    (stage17Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage17Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage18_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ (if candidate then "candidate_vto_copy_3" else "vto_copy_3") ∨ n ≤ offset) :
    (stage18Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage18Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage19_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat)
    (s : State α) (q : RegionName) (offset : Nat)
    (outside : q ≠ "out" ∨ n ≤ offset) :
    (stage19Execution M candidate n s).val.mem q offset = s.mem q offset := by
  cases candidate
  all_goals
    simp only [stage19Execution, Bool.false_eq_true, ↓reduceIte] at outside ⊢
    exact dense_frame n _ _ _ q offset outside

theorem stage0_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "input0" i.val = right.mem "input0" i.val) (i : Fin n) :
    (stage0Execution M Bool.false n left).val.mem "vto_copy" i.val =
      (stage0Execution M Bool.true n right).val.mem "candidate_vto_copy" i.val := by
  have r0 : left.mem "input0" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "input0" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_0_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage0Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vto_copy" _ _ i.val i.isLt, dense_at n "candidate_vto_copy" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod, r0]

theorem stage1_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin n) :
    (stage1Execution M Bool.false n left).val.mem "vpow_1" i.val =
      (stage1Execution M Bool.true n right).val.mem "candidate_vpow_1" i.val := by
  have r0 : left.mem "vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_1_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage1Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vpow_1" _ _ i.val i.isLt, dense_at n "candidate_vpow_1" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod, r0]

theorem stage2_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vpow_1" i.val = right.mem "candidate_vpow_1" i.val) (i : Fin n) :
    (stage2Execution M Bool.false n left).val.mem "vmean" i.val =
      (stage2Execution M Bool.true n right).val.mem "candidate_vmean" i.val := by
  have r0 (a : TileIndex [n,128]) : left.mem "vpow_1" (((((a.1.val / 2048) % 2) * 262144) + (((a.1.val / 16) % 128) * 2048) + ((a.1.val % 16) * 128) + a.2.1.val)) = right.mem "candidate_vpow_1" (((((a.1.val / 2048) % 2) * 262144) + (((a.1.val / 16) % 128) * 2048) + ((a.1.val % 16) * 128) + a.2.1.val)) := h0 ⟨_, read_bound_2_0 n bounded a⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage2Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmean" _ _ i.val i.isLt, dense_at n "candidate_vmean" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod, r0]

theorem stage3_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vmean" i.val = right.mem "candidate_vmean" i.val) (i : Fin n) :
    (stage3Execution M Bool.false n left).val.mem "vadd" i.val =
      (stage3Execution M Bool.true n right).val.mem "candidate_vadd" i.val := by
  have r0 : left.mem "vmean" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vmean" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h0 ⟨_, read_bound_3_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage3Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vadd" _ _ i.val i.isLt, dense_at n "candidate_vadd" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage4_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vadd" i.val = right.mem "candidate_vadd" i.val) (i : Fin n) :
    (stage4Execution M Bool.false n left).val.mem "vrsqrt" i.val =
      (stage4Execution M Bool.true n right).val.mem "candidate_vrsqrt" i.val := by
  have r0 : left.mem "vadd" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vadd" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h0 ⟨_, read_bound_4_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage4Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vrsqrt" _ _ i.val i.isLt, dense_at n "candidate_vrsqrt" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage5_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "input1" i.val = right.mem "input1" i.val) (i : Fin n) :
    (stage5Execution M Bool.false n left).val.mem "vto_copy_2" i.val =
      (stage5Execution M Bool.true n right).val.mem "candidate_vto_copy_2" i.val := by
  have r0 : left.mem "input1" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "input1" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_5_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage5Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vto_copy_2" _ _ i.val i.isLt, dense_at n "candidate_vto_copy_2" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage6_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy_2" i.val = right.mem "candidate_vto_copy_2" i.val)
    (h1 : ∀ i : Fin 128, left.mem "parameter0" i.val = right.mem "parameter0" i.val) (i : Fin n) :
    (stage6Execution M Bool.false n left).val.mem "vmul_2" i.val =
      (stage6Execution M Bool.true n right).val.mem "candidate_vmul_2" i.val := by
  have r0 : left.mem "vto_copy_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vto_copy_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_6_0 n bounded i⟩
  have r1 : left.mem "parameter0" ((i.val % 128)) = right.mem "parameter0" ((i.val % 128)) := h1 ⟨_, read_bound_6_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage6Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_2" _ _ i.val i.isLt, dense_at n "candidate_vmul_2" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage7_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_2" i.val = right.mem "candidate_vmul_2" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin n) :
    (stage7Execution M Bool.false n left).val.mem "vmul_3" i.val =
      (stage7Execution M Bool.true n right).val.mem "candidate_vmul_3" i.val := by
  have r0 : left.mem "vmul_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vmul_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_7_0 n bounded i⟩
  have r1 : left.mem "vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h1 ⟨_, read_bound_7_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage7Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_3" _ _ i.val i.isLt, dense_at n "candidate_vmul_3" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage8_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_2" i.val = right.mem "candidate_vmul_2" i.val)
    (h1 : ∀ i : Fin 4096, left.mem "vrsqrt" i.val = right.mem "candidate_vrsqrt" i.val) (i : Fin n) :
    (stage8Execution M Bool.false n left).val.mem "vmul_4" i.val =
      (stage8Execution M Bool.true n right).val.mem "candidate_vmul_4" i.val := by
  have r0 : left.mem "vmul_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vmul_2" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_8_0 n bounded i⟩
  have r1 : left.mem "vrsqrt" (((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16))) = right.mem "candidate_vrsqrt" (((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16))) := h1 ⟨_, read_bound_8_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage8Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_4" _ _ i.val i.isLt, dense_at n "candidate_vmul_4" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage9_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_3" i.val = right.mem "candidate_vmul_3" i.val) (i : Fin n) :
    (stage9Execution M Bool.false n left).val.mem "vsum_1" i.val =
      (stage9Execution M Bool.true n right).val.mem "candidate_vsum_1" i.val := by
  have r0 (a : TileIndex [n,128]) : left.mem "vmul_3" (((((a.1.val / 2048) % 2) * 262144) + (((a.1.val / 16) % 128) * 2048) + ((a.1.val % 16) * 128) + a.2.1.val)) = right.mem "candidate_vmul_3" (((((a.1.val / 2048) % 2) * 262144) + (((a.1.val / 16) % 128) * 2048) + ((a.1.val % 16) * 128) + a.2.1.val)) := h0 ⟨_, read_bound_9_0 n bounded a⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage9Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vsum_1" _ _ i.val i.isLt, dense_at n "candidate_vsum_1" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage10_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vrsqrt" i.val = right.mem "candidate_vrsqrt" i.val) (i : Fin n) :
    (stage10Execution M Bool.false n left).val.mem "vpow_2" i.val =
      (stage10Execution M Bool.true n right).val.mem "candidate_vpow_2" i.val := by
  have r0 : left.mem "vrsqrt" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vrsqrt" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h0 ⟨_, read_bound_10_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage10Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vpow_2" _ _ i.val i.isLt, dense_at n "candidate_vpow_2" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage11_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vsum_1" i.val = right.mem "candidate_vsum_1" i.val) (i : Fin n) :
    (stage11Execution M Bool.false n left).val.mem "vmul_5" i.val =
      (stage11Execution M Bool.true n right).val.mem "candidate_vmul_5" i.val := by
  have r0 : left.mem "vsum_1" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vsum_1" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h0 ⟨_, read_bound_11_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage11Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_5" _ _ i.val i.isLt, dense_at n "candidate_vmul_5" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage12_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 4096)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vmul_5" i.val = right.mem "candidate_vmul_5" i.val)
    (h1 : ∀ i : Fin 4096, left.mem "vpow_2" i.val = right.mem "candidate_vpow_2" i.val) (i : Fin n) :
    (stage12Execution M Bool.false n left).val.mem "vmul_6" i.val =
      (stage12Execution M Bool.true n right).val.mem "candidate_vmul_6" i.val := by
  have r0 : left.mem "vmul_5" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vmul_5" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h0 ⟨_, read_bound_12_0 n bounded i⟩
  have r1 : left.mem "vpow_2" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) = right.mem "candidate_vpow_2" (((((i.val / 2048) % 2) * 2048) + (((i.val / 16) % 128) * 16) + (i.val % 16))) := h1 ⟨_, read_bound_12_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage12Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_6" _ _ i.val i.isLt, dense_at n "candidate_vmul_6" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage13_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 4096, left.mem "vmul_6" i.val = right.mem "candidate_vmul_6" i.val) (i : Fin n) :
    (stage13Execution M Bool.false n left).val.mem "vdiv" i.val =
      (stage13Execution M Bool.true n right).val.mem "candidate_vdiv" i.val := by
  have r0 : left.mem "vmul_6" (((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16))) = right.mem "candidate_vmul_6" (((((i.val / 262144) % 2) * 2048) + (((i.val / 2048) % 128) * 16) + ((i.val / 128) % 16))) := h0 ⟨_, read_bound_13_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage13Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vdiv" _ _ i.val i.isLt, dense_at n "candidate_vdiv" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage14_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin n) :
    (stage14Execution M Bool.false n left).val.mem "vpow_3" i.val =
      (stage14Execution M Bool.true n right).val.mem "candidate_vpow_3" i.val := by
  have r0 : left.mem "vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vto_copy" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_14_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage14Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vpow_3" _ _ i.val i.isLt, dense_at n "candidate_vpow_3" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage15_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vpow_3" i.val = right.mem "candidate_vpow_3" i.val) (i : Fin n) :
    (stage15Execution M Bool.false n left).val.mem "vmul_7" i.val =
      (stage15Execution M Bool.true n right).val.mem "candidate_vmul_7" i.val := by
  have r0 : left.mem "vpow_3" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vpow_3" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_15_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage15Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_7" _ _ i.val i.isLt, dense_at n "candidate_vmul_7" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage16_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vdiv" i.val = right.mem "candidate_vdiv" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vmul_7" i.val = right.mem "candidate_vmul_7" i.val) (i : Fin n) :
    (stage16Execution M Bool.false n left).val.mem "vmul_8" i.val =
      (stage16Execution M Bool.true n right).val.mem "candidate_vmul_8" i.val := by
  have r0 : left.mem "vdiv" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vdiv" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_16_0 n bounded i⟩
  have r1 : left.mem "vmul_7" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vmul_7" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h1 ⟨_, read_bound_16_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage16Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vmul_8" _ _ i.val i.isLt, dense_at n "candidate_vmul_8" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage17_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_4" i.val = right.mem "candidate_vmul_4" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vmul_8" i.val = right.mem "candidate_vmul_8" i.val) (i : Fin n) :
    (stage17Execution M Bool.false n left).val.mem "vadd_1" i.val =
      (stage17Execution M Bool.true n right).val.mem "candidate_vadd_1" i.val := by
  have r0 : left.mem "vmul_4" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vmul_4" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_17_0 n bounded i⟩
  have r1 : left.mem "vmul_8" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vmul_8" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h1 ⟨_, read_bound_17_1 n bounded i⟩
  simp only [Nat.sub_zero] at r0 r1
  simp only [stage17Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vadd_1" _ _ i.val i.isLt, dense_at n "candidate_vadd_1" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0, r1]

theorem stage18_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vadd_1" i.val = right.mem "candidate_vadd_1" i.val) (i : Fin n) :
    (stage18Execution M Bool.false n left).val.mem "vto_copy_3" i.val =
      (stage18Execution M Bool.true n right).val.mem "candidate_vto_copy_3" i.val := by
  have r0 : left.mem "vadd_1" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vadd_1" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_18_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage18Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "vto_copy_3" _ _ i.val i.isLt, dense_at n "candidate_vto_copy_3" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

theorem stage19_same {α : Type} [Inhabited α] (M : Algebra α) (n : Nat) (bounded : n ≤ 524288)
    (left right : State α)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy_3" i.val = right.mem "candidate_vto_copy_3" i.val) (i : Fin n) :
    (stage19Execution M Bool.false n left).val.mem "out" i.val =
      (stage19Execution M Bool.true n right).val.mem "out" i.val := by
  have r0 : left.mem "vto_copy_3" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) = right.mem "candidate_vto_copy_3" (((((i.val / 262144) % 2) * 262144) + (((i.val / 2048) % 128) * 2048) + (((i.val / 128) % 16) * 128) + (i.val % 128))) := h0 ⟨_, read_bound_19_0 n bounded i⟩
  simp only [Nat.sub_zero] at r0
  simp only [stage19Execution, Bool.false_eq_true, ↓reduceIte]
  rw [dense_at n "out" _ _ i.val i.isLt, dense_at n "out" _ _ i.val i.isLt]
  simpa only [ofFloat, toFloat, integralMod,epsilon_literal,FP.Software.fp32Context, r0]

structure Trace {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (initial : State α) where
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
  s14 : State α
  s15 : State α
  s16 : State α
  s17 : State α
  s18 : State α
  s19 : State α
  h0 : run (model M) (stage0 candidate 524288).surfaceBody initial = some s0
  h1 : run (model M) (stage1 candidate 524288).surfaceBody s0 = some s1
  h2 : run (model M) (stage2 candidate 4096).surfaceBody s1 = some s2
  h3 : run (model M) (stage3 candidate 4096).surfaceBody s2 = some s3
  h4 : run (model M) (stage4 candidate 4096).surfaceBody s3 = some s4
  h5 : run (model M) (stage5 candidate 524288).surfaceBody s4 = some s5
  h6 : run (model M) (stage6 candidate 524288).surfaceBody s5 = some s6
  h7 : run (model M) (stage7 candidate 524288).surfaceBody s6 = some s7
  h8 : run (model M) (stage8 candidate 524288).surfaceBody s7 = some s8
  h9 : run (model M) (stage9 candidate 4096).surfaceBody s8 = some s9
  h10 : run (model M) (stage10 candidate 4096).surfaceBody s9 = some s10
  h11 : run (model M) (stage11 candidate 4096).surfaceBody s10 = some s11
  h12 : run (model M) (stage12 candidate 4096).surfaceBody s11 = some s12
  h13 : run (model M) (stage13 candidate 524288).surfaceBody s12 = some s13
  h14 : run (model M) (stage14 candidate 524288).surfaceBody s13 = some s14
  h15 : run (model M) (stage15 candidate 524288).surfaceBody s14 = some s15
  h16 : run (model M) (stage16 candidate 524288).surfaceBody s15 = some s16
  h17 : run (model M) (stage17 candidate 524288).surfaceBody s16 = some s17
  h18 : run (model M) (stage18 candidate 524288).surfaceBody s17 = some s18
  h19 : run (model M) (stage19 candidate 524288).surfaceBody s18 = some s19

def trace {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (initial : State α) : Trace M candidate initial := by
  obtain ⟨s0,h0⟩ := stage0Execution M candidate 524288 initial
  obtain ⟨s1,h1⟩ := stage1Execution M candidate 524288 s0
  obtain ⟨s2,h2⟩ := stage2Execution M candidate 4096 s1
  obtain ⟨s3,h3⟩ := stage3Execution M candidate 4096 s2
  obtain ⟨s4,h4⟩ := stage4Execution M candidate 4096 s3
  obtain ⟨s5,h5⟩ := stage5Execution M candidate 524288 s4
  obtain ⟨s6,h6⟩ := stage6Execution M candidate 524288 s5
  obtain ⟨s7,h7⟩ := stage7Execution M candidate 524288 s6
  obtain ⟨s8,h8⟩ := stage8Execution M candidate 524288 s7
  obtain ⟨s9,h9⟩ := stage9Execution M candidate 4096 s8
  obtain ⟨s10,h10⟩ := stage10Execution M candidate 4096 s9
  obtain ⟨s11,h11⟩ := stage11Execution M candidate 4096 s10
  obtain ⟨s12,h12⟩ := stage12Execution M candidate 4096 s11
  obtain ⟨s13,h13⟩ := stage13Execution M candidate 524288 s12
  obtain ⟨s14,h14⟩ := stage14Execution M candidate 524288 s13
  obtain ⟨s15,h15⟩ := stage15Execution M candidate 524288 s14
  obtain ⟨s16,h16⟩ := stage16Execution M candidate 524288 s15
  obtain ⟨s17,h17⟩ := stage17Execution M candidate 524288 s16
  obtain ⟨s18,h18⟩ := stage18Execution M candidate 524288 s17
  obtain ⟨s19,h19⟩ := stage19Execution M candidate 524288 s18
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩

theorem trace_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (initial : State α) (t : Trace M candidate initial) :
    run (model M) (source candidate).surfaceBody initial = some t.s19 := by
  rw [source_stages]
  rw [run_append, t.h0]
  simp only [Option.bind_some]
  rw [run_append, t.h1]
  simp only [Option.bind_some]
  rw [run_append, t.h2]
  simp only [Option.bind_some]
  rw [run_append, t.h3]
  simp only [Option.bind_some]
  rw [run_append, t.h4]
  simp only [Option.bind_some]
  rw [run_append, t.h5]
  simp only [Option.bind_some]
  rw [run_append, t.h6]
  simp only [Option.bind_some]
  rw [run_append, t.h7]
  simp only [Option.bind_some]
  rw [run_append, t.h8]
  simp only [Option.bind_some]
  rw [run_append, t.h9]
  simp only [Option.bind_some]
  rw [run_append, t.h10]
  simp only [Option.bind_some]
  rw [run_append, t.h11]
  simp only [Option.bind_some]
  rw [run_append, t.h12]
  simp only [Option.bind_some]
  rw [run_append, t.h13]
  simp only [Option.bind_some]
  rw [run_append, t.h14]
  simp only [Option.bind_some]
  rw [run_append, t.h15]
  simp only [Option.bind_some]
  rw [run_append, t.h16]
  simp only [Option.bind_some]
  rw [run_append, t.h17]
  simp only [Option.bind_some]
  rw [run_append, t.h18]
  simp only [Option.bind_some]
  exact t.h19

theorem stage0_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage0 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vto_copy" else "vto_copy") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage0Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage0Execution M candidate 524288 s).property)
  rw [eq]
  exact stage0_frame M candidate 524288 s q offset outside

theorem stage0_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage0 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage0 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "input0" i.val = right.mem "input0" i.val) (i : Fin 524288) :
    lout.mem "vto_copy" i.val = rout.mem "candidate_vto_copy" i.val := by
  have el : lout = (stage0Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage0Execution M Bool.false 524288 left).property)
  have er : rout = (stage0Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage0Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage0_same M 524288 (by decide) left right h0 i

theorem stage1_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage1 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vpow_1" else "vpow_1") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage1Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage1Execution M candidate 524288 s).property)
  rw [eq]
  exact stage1_frame M candidate 524288 s q offset outside

theorem stage1_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage1 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage1 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin 524288) :
    lout.mem "vpow_1" i.val = rout.mem "candidate_vpow_1" i.val := by
  have el : lout = (stage1Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage1Execution M Bool.false 524288 left).property)
  have er : rout = (stage1Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage1Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage1_same M 524288 (by decide) left right h0 i

theorem stage2_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage2 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmean" else "vmean") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage2Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage2Execution M candidate 4096 s).property)
  rw [eq]
  exact stage2_frame M candidate 4096 s q offset outside

theorem stage2_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage2 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage2 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vpow_1" i.val = right.mem "candidate_vpow_1" i.val) (i : Fin 4096) :
    lout.mem "vmean" i.val = rout.mem "candidate_vmean" i.val := by
  have el : lout = (stage2Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage2Execution M Bool.false 4096 left).property)
  have er : rout = (stage2Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage2Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage2_same M 4096 (by decide) left right h0 i

theorem stage3_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage3 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vadd" else "vadd") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage3Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage3Execution M candidate 4096 s).property)
  rw [eq]
  exact stage3_frame M candidate 4096 s q offset outside

theorem stage3_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage3 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage3 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vmean" i.val = right.mem "candidate_vmean" i.val) (i : Fin 4096) :
    lout.mem "vadd" i.val = rout.mem "candidate_vadd" i.val := by
  have el : lout = (stage3Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage3Execution M Bool.false 4096 left).property)
  have er : rout = (stage3Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage3Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage3_same M 4096 (by decide) left right h0 i

theorem stage4_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage4 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vrsqrt" else "vrsqrt") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage4Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage4Execution M candidate 4096 s).property)
  rw [eq]
  exact stage4_frame M candidate 4096 s q offset outside

theorem stage4_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage4 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage4 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vadd" i.val = right.mem "candidate_vadd" i.val) (i : Fin 4096) :
    lout.mem "vrsqrt" i.val = rout.mem "candidate_vrsqrt" i.val := by
  have el : lout = (stage4Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage4Execution M Bool.false 4096 left).property)
  have er : rout = (stage4Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage4Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage4_same M 4096 (by decide) left right h0 i

theorem stage5_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage5 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vto_copy_2" else "vto_copy_2") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage5Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage5Execution M candidate 524288 s).property)
  rw [eq]
  exact stage5_frame M candidate 524288 s q offset outside

theorem stage5_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage5 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage5 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "input1" i.val = right.mem "input1" i.val) (i : Fin 524288) :
    lout.mem "vto_copy_2" i.val = rout.mem "candidate_vto_copy_2" i.val := by
  have el : lout = (stage5Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage5Execution M Bool.false 524288 left).property)
  have er : rout = (stage5Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage5Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage5_same M 524288 (by decide) left right h0 i

theorem stage6_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage6 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_2" else "vmul_2") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage6Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage6Execution M candidate 524288 s).property)
  rw [eq]
  exact stage6_frame M candidate 524288 s q offset outside

theorem stage6_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage6 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage6 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy_2" i.val = right.mem "candidate_vto_copy_2" i.val)
    (h1 : ∀ i : Fin 128, left.mem "parameter0" i.val = right.mem "parameter0" i.val) (i : Fin 524288) :
    lout.mem "vmul_2" i.val = rout.mem "candidate_vmul_2" i.val := by
  have el : lout = (stage6Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage6Execution M Bool.false 524288 left).property)
  have er : rout = (stage6Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage6Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage6_same M 524288 (by decide) left right h0 h1 i

theorem stage7_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage7 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_3" else "vmul_3") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage7Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage7Execution M candidate 524288 s).property)
  rw [eq]
  exact stage7_frame M candidate 524288 s q offset outside

theorem stage7_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage7 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage7 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_2" i.val = right.mem "candidate_vmul_2" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin 524288) :
    lout.mem "vmul_3" i.val = rout.mem "candidate_vmul_3" i.val := by
  have el : lout = (stage7Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage7Execution M Bool.false 524288 left).property)
  have er : rout = (stage7Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage7Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage7_same M 524288 (by decide) left right h0 h1 i

theorem stage8_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage8 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_4" else "vmul_4") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage8Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage8Execution M candidate 524288 s).property)
  rw [eq]
  exact stage8_frame M candidate 524288 s q offset outside

theorem stage8_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage8 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage8 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_2" i.val = right.mem "candidate_vmul_2" i.val)
    (h1 : ∀ i : Fin 4096, left.mem "vrsqrt" i.val = right.mem "candidate_vrsqrt" i.val) (i : Fin 524288) :
    lout.mem "vmul_4" i.val = rout.mem "candidate_vmul_4" i.val := by
  have el : lout = (stage8Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage8Execution M Bool.false 524288 left).property)
  have er : rout = (stage8Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage8Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage8_same M 524288 (by decide) left right h0 h1 i

theorem stage9_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage9 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vsum_1" else "vsum_1") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage9Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage9Execution M candidate 4096 s).property)
  rw [eq]
  exact stage9_frame M candidate 4096 s q offset outside

theorem stage9_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage9 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage9 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_3" i.val = right.mem "candidate_vmul_3" i.val) (i : Fin 4096) :
    lout.mem "vsum_1" i.val = rout.mem "candidate_vsum_1" i.val := by
  have el : lout = (stage9Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage9Execution M Bool.false 4096 left).property)
  have er : rout = (stage9Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage9Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage9_same M 4096 (by decide) left right h0 i

theorem stage10_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage10 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vpow_2" else "vpow_2") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage10Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage10Execution M candidate 4096 s).property)
  rw [eq]
  exact stage10_frame M candidate 4096 s q offset outside

theorem stage10_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage10 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage10 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vrsqrt" i.val = right.mem "candidate_vrsqrt" i.val) (i : Fin 4096) :
    lout.mem "vpow_2" i.val = rout.mem "candidate_vpow_2" i.val := by
  have el : lout = (stage10Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage10Execution M Bool.false 4096 left).property)
  have er : rout = (stage10Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage10Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage10_same M 4096 (by decide) left right h0 i

theorem stage11_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage11 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_5" else "vmul_5") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage11Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage11Execution M candidate 4096 s).property)
  rw [eq]
  exact stage11_frame M candidate 4096 s q offset outside

theorem stage11_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage11 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage11 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vsum_1" i.val = right.mem "candidate_vsum_1" i.val) (i : Fin 4096) :
    lout.mem "vmul_5" i.val = rout.mem "candidate_vmul_5" i.val := by
  have el : lout = (stage11Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage11Execution M Bool.false 4096 left).property)
  have er : rout = (stage11Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage11Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage11_same M 4096 (by decide) left right h0 i

theorem stage12_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage12 candidate 4096).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_6" else "vmul_6") ∨ 4096 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage12Execution M candidate 4096 s).val :=
    Option.some.inj (executed.symm.trans (stage12Execution M candidate 4096 s).property)
  rw [eq]
  exact stage12_frame M candidate 4096 s q offset outside

theorem stage12_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage12 Bool.false 4096).surfaceBody left = some lout)
    (re : run (model M) (stage12 Bool.true 4096).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vmul_5" i.val = right.mem "candidate_vmul_5" i.val)
    (h1 : ∀ i : Fin 4096, left.mem "vpow_2" i.val = right.mem "candidate_vpow_2" i.val) (i : Fin 4096) :
    lout.mem "vmul_6" i.val = rout.mem "candidate_vmul_6" i.val := by
  have el : lout = (stage12Execution M Bool.false 4096 left).val :=
    Option.some.inj (le.symm.trans (stage12Execution M Bool.false 4096 left).property)
  have er : rout = (stage12Execution M Bool.true 4096 right).val :=
    Option.some.inj (re.symm.trans (stage12Execution M Bool.true 4096 right).property)
  rw [el,er]
  exact stage12_same M 4096 (by decide) left right h0 h1 i

theorem stage13_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage13 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vdiv" else "vdiv") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage13Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage13Execution M candidate 524288 s).property)
  rw [eq]
  exact stage13_frame M candidate 524288 s q offset outside

theorem stage13_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage13 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage13 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 4096, left.mem "vmul_6" i.val = right.mem "candidate_vmul_6" i.val) (i : Fin 524288) :
    lout.mem "vdiv" i.val = rout.mem "candidate_vdiv" i.val := by
  have el : lout = (stage13Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage13Execution M Bool.false 524288 left).property)
  have er : rout = (stage13Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage13Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage13_same M 524288 (by decide) left right h0 i

theorem stage14_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage14 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vpow_3" else "vpow_3") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage14Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage14Execution M candidate 524288 s).property)
  rw [eq]
  exact stage14_frame M candidate 524288 s q offset outside

theorem stage14_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage14 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage14 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy" i.val = right.mem "candidate_vto_copy" i.val) (i : Fin 524288) :
    lout.mem "vpow_3" i.val = rout.mem "candidate_vpow_3" i.val := by
  have el : lout = (stage14Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage14Execution M Bool.false 524288 left).property)
  have er : rout = (stage14Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage14Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage14_same M 524288 (by decide) left right h0 i

theorem stage15_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage15 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_7" else "vmul_7") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage15Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage15Execution M candidate 524288 s).property)
  rw [eq]
  exact stage15_frame M candidate 524288 s q offset outside

theorem stage15_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage15 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage15 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vpow_3" i.val = right.mem "candidate_vpow_3" i.val) (i : Fin 524288) :
    lout.mem "vmul_7" i.val = rout.mem "candidate_vmul_7" i.val := by
  have el : lout = (stage15Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage15Execution M Bool.false 524288 left).property)
  have er : rout = (stage15Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage15Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage15_same M 524288 (by decide) left right h0 i

theorem stage16_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage16 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vmul_8" else "vmul_8") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage16Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage16Execution M candidate 524288 s).property)
  rw [eq]
  exact stage16_frame M candidate 524288 s q offset outside

theorem stage16_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage16 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage16 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vdiv" i.val = right.mem "candidate_vdiv" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vmul_7" i.val = right.mem "candidate_vmul_7" i.val) (i : Fin 524288) :
    lout.mem "vmul_8" i.val = rout.mem "candidate_vmul_8" i.val := by
  have el : lout = (stage16Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage16Execution M Bool.false 524288 left).property)
  have er : rout = (stage16Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage16Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage16_same M 524288 (by decide) left right h0 h1 i

theorem stage17_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage17 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vadd_1" else "vadd_1") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage17Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage17Execution M candidate 524288 s).property)
  rw [eq]
  exact stage17_frame M candidate 524288 s q offset outside

theorem stage17_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage17 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage17 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vmul_4" i.val = right.mem "candidate_vmul_4" i.val)
    (h1 : ∀ i : Fin 524288, left.mem "vmul_8" i.val = right.mem "candidate_vmul_8" i.val) (i : Fin 524288) :
    lout.mem "vadd_1" i.val = rout.mem "candidate_vadd_1" i.val := by
  have el : lout = (stage17Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage17Execution M Bool.false 524288 left).property)
  have er : rout = (stage17Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage17Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage17_same M 524288 (by decide) left right h0 h1 i

theorem stage18_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage18 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ (if candidate then "candidate_vto_copy_3" else "vto_copy_3") ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage18Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage18Execution M candidate 524288 s).property)
  rw [eq]
  exact stage18_frame M candidate 524288 s q offset outside

theorem stage18_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage18 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage18 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vadd_1" i.val = right.mem "candidate_vadd_1" i.val) (i : Fin 524288) :
    lout.mem "vto_copy_3" i.val = rout.mem "candidate_vto_copy_3" i.val := by
  have el : lout = (stage18Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage18Execution M Bool.false 524288 left).property)
  have er : rout = (stage18Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage18Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage18_same M 524288 (by decide) left right h0 i

theorem stage19_frame_run {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (s t : State α) (executed : run (model M) (stage19 candidate 524288).surfaceBody s = some t)
    (q : RegionName) (offset : Nat) (outside : q ≠ "out" ∨ 524288 ≤ offset) :
    t.mem q offset = s.mem q offset := by
  have eq : t = (stage19Execution M candidate 524288 s).val :=
    Option.some.inj (executed.symm.trans (stage19Execution M candidate 524288 s).property)
  rw [eq]
  exact stage19_frame M candidate 524288 s q offset outside

theorem stage19_same_run {α : Type} [Inhabited α] (M : Algebra α)
    (left right lout rout : State α)
    (le : run (model M) (stage19 Bool.false 524288).surfaceBody left = some lout)
    (re : run (model M) (stage19 Bool.true 524288).surfaceBody right = some rout)
    (h0 : ∀ i : Fin 524288, left.mem "vto_copy_3" i.val = right.mem "candidate_vto_copy_3" i.val) (i : Fin 524288) :
    lout.mem "out" i.val = rout.mem "out" i.val := by
  have el : lout = (stage19Execution M Bool.false 524288 left).val :=
    Option.some.inj (le.symm.trans (stage19Execution M Bool.false 524288 left).property)
  have er : rout = (stage19Execution M Bool.true 524288 right).val :=
    Option.some.inj (re.symm.trans (stage19Execution M Bool.true 524288 right).property)
  rw [el,er]
  exact stage19_same M 524288 (by decide) left right h0 i

theorem trace_same_output {α : Type} [Inhabited α] (M : Algebra α)
    (initial : State α) (left : Trace M Bool.false initial) (right : Trace M Bool.true initial) (i : Fin 524288) :
    left.s19.mem "out" i.val = right.s19.mem "out" i.val := by
  have d0_0 : ∀ k : Fin 524288, initial.mem "input0" k.val = initial.mem "input0" k.val := by
    intro k
    try rfl
  have v0 : ∀ k : Fin 524288, left.s0.mem "vto_copy" k.val = right.s0.mem "candidate_vto_copy" k.val := by
    intro k
    exact stage0_same_run M initial initial left.s0 right.s0 left.h0 right.h0 d0_0 k
  have d1_0 : ∀ k : Fin 524288, left.s0.mem "vto_copy" k.val = right.s0.mem "candidate_vto_copy" k.val := by
    intro k
    exact v0 k
  have v1 : ∀ k : Fin 524288, left.s1.mem "vpow_1" k.val = right.s1.mem "candidate_vpow_1" k.val := by
    intro k
    exact stage1_same_run M left.s0 right.s0 left.s1 right.s1 left.h1 right.h1 d1_0 k
  have d2_0 : ∀ k : Fin 524288, left.s1.mem "vpow_1" k.val = right.s1.mem "candidate_vpow_1" k.val := by
    intro k
    exact v1 k
  have v2 : ∀ k : Fin 4096, left.s2.mem "vmean" k.val = right.s2.mem "candidate_vmean" k.val := by
    intro k
    exact stage2_same_run M left.s1 right.s1 left.s2 right.s2 left.h2 right.h2 d2_0 k
  have d3_0 : ∀ k : Fin 4096, left.s2.mem "vmean" k.val = right.s2.mem "candidate_vmean" k.val := by
    intro k
    exact v2 k
  have v3 : ∀ k : Fin 4096, left.s3.mem "vadd" k.val = right.s3.mem "candidate_vadd" k.val := by
    intro k
    exact stage3_same_run M left.s2 right.s2 left.s3 right.s3 left.h3 right.h3 d3_0 k
  have d4_0 : ∀ k : Fin 4096, left.s3.mem "vadd" k.val = right.s3.mem "candidate_vadd" k.val := by
    intro k
    exact v3 k
  have v4 : ∀ k : Fin 4096, left.s4.mem "vrsqrt" k.val = right.s4.mem "candidate_vrsqrt" k.val := by
    intro k
    exact stage4_same_run M left.s3 right.s3 left.s4 right.s4 left.h4 right.h4 d4_0 k
  have d5_0 : ∀ k : Fin 524288, left.s4.mem "input1" k.val = right.s4.mem "input1" k.val := by
    intro k
    rw [stage4_frame_run M Bool.false left.s3 left.s4 left.h4 "input1" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.true right.s3 right.s4 right.h4 "input1" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.false left.s2 left.s3 left.h3 "input1" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.true right.s2 right.s3 right.h3 "input1" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.false left.s1 left.s2 left.h2 "input1" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.true right.s1 right.s2 right.h2 "input1" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.false left.s0 left.s1 left.h1 "input1" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.true right.s0 right.s1 right.h1 "input1" k.val (Or.inl (by decide)),
      stage0_frame_run M Bool.false initial left.s0 left.h0 "input1" k.val (Or.inl (by decide)),
      stage0_frame_run M Bool.true initial right.s0 right.h0 "input1" k.val (Or.inl (by decide))]
    try rfl
  have v5 : ∀ k : Fin 524288, left.s5.mem "vto_copy_2" k.val = right.s5.mem "candidate_vto_copy_2" k.val := by
    intro k
    exact stage5_same_run M left.s4 right.s4 left.s5 right.s5 left.h5 right.h5 d5_0 k
  have d6_0 : ∀ k : Fin 524288, left.s5.mem "vto_copy_2" k.val = right.s5.mem "candidate_vto_copy_2" k.val := by
    intro k
    exact v5 k
  have d6_1 : ∀ k : Fin 128, left.s5.mem "parameter0" k.val = right.s5.mem "parameter0" k.val := by
    intro k
    rw [stage5_frame_run M Bool.false left.s4 left.s5 left.h5 "parameter0" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.true right.s4 right.s5 right.h5 "parameter0" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.false left.s3 left.s4 left.h4 "parameter0" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.true right.s3 right.s4 right.h4 "parameter0" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.false left.s2 left.s3 left.h3 "parameter0" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.true right.s2 right.s3 right.h3 "parameter0" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.false left.s1 left.s2 left.h2 "parameter0" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.true right.s1 right.s2 right.h2 "parameter0" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.false left.s0 left.s1 left.h1 "parameter0" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.true right.s0 right.s1 right.h1 "parameter0" k.val (Or.inl (by decide)),
      stage0_frame_run M Bool.false initial left.s0 left.h0 "parameter0" k.val (Or.inl (by decide)),
      stage0_frame_run M Bool.true initial right.s0 right.h0 "parameter0" k.val (Or.inl (by decide))]
    try rfl
  have v6 : ∀ k : Fin 524288, left.s6.mem "vmul_2" k.val = right.s6.mem "candidate_vmul_2" k.val := by
    intro k
    exact stage6_same_run M left.s5 right.s5 left.s6 right.s6 left.h6 right.h6 d6_0 d6_1 k
  have d7_0 : ∀ k : Fin 524288, left.s6.mem "vmul_2" k.val = right.s6.mem "candidate_vmul_2" k.val := by
    intro k
    exact v6 k
  have d7_1 : ∀ k : Fin 524288, left.s6.mem "vto_copy" k.val = right.s6.mem "candidate_vto_copy" k.val := by
    intro k
    rw [stage6_frame_run M Bool.false left.s5 left.s6 left.h6 "vto_copy" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.true right.s5 right.s6 right.h6 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.false left.s4 left.s5 left.h5 "vto_copy" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.true right.s4 right.s5 right.h5 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.false left.s3 left.s4 left.h4 "vto_copy" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.true right.s3 right.s4 right.h4 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.false left.s2 left.s3 left.h3 "vto_copy" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.true right.s2 right.s3 right.h3 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.false left.s1 left.s2 left.h2 "vto_copy" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.true right.s1 right.s2 right.h2 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.false left.s0 left.s1 left.h1 "vto_copy" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.true right.s0 right.s1 right.h1 "candidate_vto_copy" k.val (Or.inl (by decide))]
    exact v0 k
  have v7 : ∀ k : Fin 524288, left.s7.mem "vmul_3" k.val = right.s7.mem "candidate_vmul_3" k.val := by
    intro k
    exact stage7_same_run M left.s6 right.s6 left.s7 right.s7 left.h7 right.h7 d7_0 d7_1 k
  have d8_0 : ∀ k : Fin 524288, left.s7.mem "vmul_2" k.val = right.s7.mem "candidate_vmul_2" k.val := by
    intro k
    rw [stage7_frame_run M Bool.false left.s6 left.s7 left.h7 "vmul_2" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.true right.s6 right.s7 right.h7 "candidate_vmul_2" k.val (Or.inl (by decide))]
    exact v6 k
  have d8_1 : ∀ k : Fin 4096, left.s7.mem "vrsqrt" k.val = right.s7.mem "candidate_vrsqrt" k.val := by
    intro k
    rw [stage7_frame_run M Bool.false left.s6 left.s7 left.h7 "vrsqrt" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.true right.s6 right.s7 right.h7 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.false left.s5 left.s6 left.h6 "vrsqrt" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.true right.s5 right.s6 right.h6 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.false left.s4 left.s5 left.h5 "vrsqrt" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.true right.s4 right.s5 right.h5 "candidate_vrsqrt" k.val (Or.inl (by decide))]
    exact v4 k
  have v8 : ∀ k : Fin 524288, left.s8.mem "vmul_4" k.val = right.s8.mem "candidate_vmul_4" k.val := by
    intro k
    exact stage8_same_run M left.s7 right.s7 left.s8 right.s8 left.h8 right.h8 d8_0 d8_1 k
  have d9_0 : ∀ k : Fin 524288, left.s8.mem "vmul_3" k.val = right.s8.mem "candidate_vmul_3" k.val := by
    intro k
    rw [stage8_frame_run M Bool.false left.s7 left.s8 left.h8 "vmul_3" k.val (Or.inl (by decide)),
      stage8_frame_run M Bool.true right.s7 right.s8 right.h8 "candidate_vmul_3" k.val (Or.inl (by decide))]
    exact v7 k
  have v9 : ∀ k : Fin 4096, left.s9.mem "vsum_1" k.val = right.s9.mem "candidate_vsum_1" k.val := by
    intro k
    exact stage9_same_run M left.s8 right.s8 left.s9 right.s9 left.h9 right.h9 d9_0 k
  have d10_0 : ∀ k : Fin 4096, left.s9.mem "vrsqrt" k.val = right.s9.mem "candidate_vrsqrt" k.val := by
    intro k
    rw [stage9_frame_run M Bool.false left.s8 left.s9 left.h9 "vrsqrt" k.val (Or.inl (by decide)),
      stage9_frame_run M Bool.true right.s8 right.s9 right.h9 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage8_frame_run M Bool.false left.s7 left.s8 left.h8 "vrsqrt" k.val (Or.inl (by decide)),
      stage8_frame_run M Bool.true right.s7 right.s8 right.h8 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.false left.s6 left.s7 left.h7 "vrsqrt" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.true right.s6 right.s7 right.h7 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.false left.s5 left.s6 left.h6 "vrsqrt" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.true right.s5 right.s6 right.h6 "candidate_vrsqrt" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.false left.s4 left.s5 left.h5 "vrsqrt" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.true right.s4 right.s5 right.h5 "candidate_vrsqrt" k.val (Or.inl (by decide))]
    exact v4 k
  have v10 : ∀ k : Fin 4096, left.s10.mem "vpow_2" k.val = right.s10.mem "candidate_vpow_2" k.val := by
    intro k
    exact stage10_same_run M left.s9 right.s9 left.s10 right.s10 left.h10 right.h10 d10_0 k
  have d11_0 : ∀ k : Fin 4096, left.s10.mem "vsum_1" k.val = right.s10.mem "candidate_vsum_1" k.val := by
    intro k
    rw [stage10_frame_run M Bool.false left.s9 left.s10 left.h10 "vsum_1" k.val (Or.inl (by decide)),
      stage10_frame_run M Bool.true right.s9 right.s10 right.h10 "candidate_vsum_1" k.val (Or.inl (by decide))]
    exact v9 k
  have v11 : ∀ k : Fin 4096, left.s11.mem "vmul_5" k.val = right.s11.mem "candidate_vmul_5" k.val := by
    intro k
    exact stage11_same_run M left.s10 right.s10 left.s11 right.s11 left.h11 right.h11 d11_0 k
  have d12_0 : ∀ k : Fin 4096, left.s11.mem "vmul_5" k.val = right.s11.mem "candidate_vmul_5" k.val := by
    intro k
    exact v11 k
  have d12_1 : ∀ k : Fin 4096, left.s11.mem "vpow_2" k.val = right.s11.mem "candidate_vpow_2" k.val := by
    intro k
    rw [stage11_frame_run M Bool.false left.s10 left.s11 left.h11 "vpow_2" k.val (Or.inl (by decide)),
      stage11_frame_run M Bool.true right.s10 right.s11 right.h11 "candidate_vpow_2" k.val (Or.inl (by decide))]
    exact v10 k
  have v12 : ∀ k : Fin 4096, left.s12.mem "vmul_6" k.val = right.s12.mem "candidate_vmul_6" k.val := by
    intro k
    exact stage12_same_run M left.s11 right.s11 left.s12 right.s12 left.h12 right.h12 d12_0 d12_1 k
  have d13_0 : ∀ k : Fin 4096, left.s12.mem "vmul_6" k.val = right.s12.mem "candidate_vmul_6" k.val := by
    intro k
    exact v12 k
  have v13 : ∀ k : Fin 524288, left.s13.mem "vdiv" k.val = right.s13.mem "candidate_vdiv" k.val := by
    intro k
    exact stage13_same_run M left.s12 right.s12 left.s13 right.s13 left.h13 right.h13 d13_0 k
  have d14_0 : ∀ k : Fin 524288, left.s13.mem "vto_copy" k.val = right.s13.mem "candidate_vto_copy" k.val := by
    intro k
    rw [stage13_frame_run M Bool.false left.s12 left.s13 left.h13 "vto_copy" k.val (Or.inl (by decide)),
      stage13_frame_run M Bool.true right.s12 right.s13 right.h13 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage12_frame_run M Bool.false left.s11 left.s12 left.h12 "vto_copy" k.val (Or.inl (by decide)),
      stage12_frame_run M Bool.true right.s11 right.s12 right.h12 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage11_frame_run M Bool.false left.s10 left.s11 left.h11 "vto_copy" k.val (Or.inl (by decide)),
      stage11_frame_run M Bool.true right.s10 right.s11 right.h11 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage10_frame_run M Bool.false left.s9 left.s10 left.h10 "vto_copy" k.val (Or.inl (by decide)),
      stage10_frame_run M Bool.true right.s9 right.s10 right.h10 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage9_frame_run M Bool.false left.s8 left.s9 left.h9 "vto_copy" k.val (Or.inl (by decide)),
      stage9_frame_run M Bool.true right.s8 right.s9 right.h9 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage8_frame_run M Bool.false left.s7 left.s8 left.h8 "vto_copy" k.val (Or.inl (by decide)),
      stage8_frame_run M Bool.true right.s7 right.s8 right.h8 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.false left.s6 left.s7 left.h7 "vto_copy" k.val (Or.inl (by decide)),
      stage7_frame_run M Bool.true right.s6 right.s7 right.h7 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.false left.s5 left.s6 left.h6 "vto_copy" k.val (Or.inl (by decide)),
      stage6_frame_run M Bool.true right.s5 right.s6 right.h6 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.false left.s4 left.s5 left.h5 "vto_copy" k.val (Or.inl (by decide)),
      stage5_frame_run M Bool.true right.s4 right.s5 right.h5 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.false left.s3 left.s4 left.h4 "vto_copy" k.val (Or.inl (by decide)),
      stage4_frame_run M Bool.true right.s3 right.s4 right.h4 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.false left.s2 left.s3 left.h3 "vto_copy" k.val (Or.inl (by decide)),
      stage3_frame_run M Bool.true right.s2 right.s3 right.h3 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.false left.s1 left.s2 left.h2 "vto_copy" k.val (Or.inl (by decide)),
      stage2_frame_run M Bool.true right.s1 right.s2 right.h2 "candidate_vto_copy" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.false left.s0 left.s1 left.h1 "vto_copy" k.val (Or.inl (by decide)),
      stage1_frame_run M Bool.true right.s0 right.s1 right.h1 "candidate_vto_copy" k.val (Or.inl (by decide))]
    exact v0 k
  have v14 : ∀ k : Fin 524288, left.s14.mem "vpow_3" k.val = right.s14.mem "candidate_vpow_3" k.val := by
    intro k
    exact stage14_same_run M left.s13 right.s13 left.s14 right.s14 left.h14 right.h14 d14_0 k
  have d15_0 : ∀ k : Fin 524288, left.s14.mem "vpow_3" k.val = right.s14.mem "candidate_vpow_3" k.val := by
    intro k
    exact v14 k
  have v15 : ∀ k : Fin 524288, left.s15.mem "vmul_7" k.val = right.s15.mem "candidate_vmul_7" k.val := by
    intro k
    exact stage15_same_run M left.s14 right.s14 left.s15 right.s15 left.h15 right.h15 d15_0 k
  have d16_0 : ∀ k : Fin 524288, left.s15.mem "vdiv" k.val = right.s15.mem "candidate_vdiv" k.val := by
    intro k
    rw [stage15_frame_run M Bool.false left.s14 left.s15 left.h15 "vdiv" k.val (Or.inl (by decide)),
      stage15_frame_run M Bool.true right.s14 right.s15 right.h15 "candidate_vdiv" k.val (Or.inl (by decide)),
      stage14_frame_run M Bool.false left.s13 left.s14 left.h14 "vdiv" k.val (Or.inl (by decide)),
      stage14_frame_run M Bool.true right.s13 right.s14 right.h14 "candidate_vdiv" k.val (Or.inl (by decide))]
    exact v13 k
  have d16_1 : ∀ k : Fin 524288, left.s15.mem "vmul_7" k.val = right.s15.mem "candidate_vmul_7" k.val := by
    intro k
    exact v15 k
  have v16 : ∀ k : Fin 524288, left.s16.mem "vmul_8" k.val = right.s16.mem "candidate_vmul_8" k.val := by
    intro k
    exact stage16_same_run M left.s15 right.s15 left.s16 right.s16 left.h16 right.h16 d16_0 d16_1 k
  have d17_0 : ∀ k : Fin 524288, left.s16.mem "vmul_4" k.val = right.s16.mem "candidate_vmul_4" k.val := by
    intro k
    rw [stage16_frame_run M Bool.false left.s15 left.s16 left.h16 "vmul_4" k.val (Or.inl (by decide)),
      stage16_frame_run M Bool.true right.s15 right.s16 right.h16 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage15_frame_run M Bool.false left.s14 left.s15 left.h15 "vmul_4" k.val (Or.inl (by decide)),
      stage15_frame_run M Bool.true right.s14 right.s15 right.h15 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage14_frame_run M Bool.false left.s13 left.s14 left.h14 "vmul_4" k.val (Or.inl (by decide)),
      stage14_frame_run M Bool.true right.s13 right.s14 right.h14 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage13_frame_run M Bool.false left.s12 left.s13 left.h13 "vmul_4" k.val (Or.inl (by decide)),
      stage13_frame_run M Bool.true right.s12 right.s13 right.h13 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage12_frame_run M Bool.false left.s11 left.s12 left.h12 "vmul_4" k.val (Or.inl (by decide)),
      stage12_frame_run M Bool.true right.s11 right.s12 right.h12 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage11_frame_run M Bool.false left.s10 left.s11 left.h11 "vmul_4" k.val (Or.inl (by decide)),
      stage11_frame_run M Bool.true right.s10 right.s11 right.h11 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage10_frame_run M Bool.false left.s9 left.s10 left.h10 "vmul_4" k.val (Or.inl (by decide)),
      stage10_frame_run M Bool.true right.s9 right.s10 right.h10 "candidate_vmul_4" k.val (Or.inl (by decide)),
      stage9_frame_run M Bool.false left.s8 left.s9 left.h9 "vmul_4" k.val (Or.inl (by decide)),
      stage9_frame_run M Bool.true right.s8 right.s9 right.h9 "candidate_vmul_4" k.val (Or.inl (by decide))]
    exact v8 k
  have d17_1 : ∀ k : Fin 524288, left.s16.mem "vmul_8" k.val = right.s16.mem "candidate_vmul_8" k.val := by
    intro k
    exact v16 k
  have v17 : ∀ k : Fin 524288, left.s17.mem "vadd_1" k.val = right.s17.mem "candidate_vadd_1" k.val := by
    intro k
    exact stage17_same_run M left.s16 right.s16 left.s17 right.s17 left.h17 right.h17 d17_0 d17_1 k
  have d18_0 : ∀ k : Fin 524288, left.s17.mem "vadd_1" k.val = right.s17.mem "candidate_vadd_1" k.val := by
    intro k
    exact v17 k
  have v18 : ∀ k : Fin 524288, left.s18.mem "vto_copy_3" k.val = right.s18.mem "candidate_vto_copy_3" k.val := by
    intro k
    exact stage18_same_run M left.s17 right.s17 left.s18 right.s18 left.h18 right.h18 d18_0 k
  have d19_0 : ∀ k : Fin 524288, left.s18.mem "vto_copy_3" k.val = right.s18.mem "candidate_vto_copy_3" k.val := by
    intro k
    exact v18 k
  have v19 : ∀ k : Fin 524288, left.s19.mem "out" k.val = right.s19.mem "out" k.val := by
    intro k
    exact stage19_same_run M left.s18 right.s18 left.s19 right.s19 left.h19 right.h19 d19_0 k
  exact v19 i

theorem trace_frame {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (initial : State α) (t : Trace M candidate initial) (q : RegionName) (offset : Nat)
    (h0 : q ≠ (if candidate then "candidate_vto_copy" else "vto_copy") ∨ 524288 ≤ offset)
    (h1 : q ≠ (if candidate then "candidate_vpow_1" else "vpow_1") ∨ 524288 ≤ offset)
    (h2 : q ≠ (if candidate then "candidate_vmean" else "vmean") ∨ 4096 ≤ offset)
    (h3 : q ≠ (if candidate then "candidate_vadd" else "vadd") ∨ 4096 ≤ offset)
    (h4 : q ≠ (if candidate then "candidate_vrsqrt" else "vrsqrt") ∨ 4096 ≤ offset)
    (h5 : q ≠ (if candidate then "candidate_vto_copy_2" else "vto_copy_2") ∨ 524288 ≤ offset)
    (h6 : q ≠ (if candidate then "candidate_vmul_2" else "vmul_2") ∨ 524288 ≤ offset)
    (h7 : q ≠ (if candidate then "candidate_vmul_3" else "vmul_3") ∨ 524288 ≤ offset)
    (h8 : q ≠ (if candidate then "candidate_vmul_4" else "vmul_4") ∨ 524288 ≤ offset)
    (h9 : q ≠ (if candidate then "candidate_vsum_1" else "vsum_1") ∨ 4096 ≤ offset)
    (h10 : q ≠ (if candidate then "candidate_vpow_2" else "vpow_2") ∨ 4096 ≤ offset)
    (h11 : q ≠ (if candidate then "candidate_vmul_5" else "vmul_5") ∨ 4096 ≤ offset)
    (h12 : q ≠ (if candidate then "candidate_vmul_6" else "vmul_6") ∨ 4096 ≤ offset)
    (h13 : q ≠ (if candidate then "candidate_vdiv" else "vdiv") ∨ 524288 ≤ offset)
    (h14 : q ≠ (if candidate then "candidate_vpow_3" else "vpow_3") ∨ 524288 ≤ offset)
    (h15 : q ≠ (if candidate then "candidate_vmul_7" else "vmul_7") ∨ 524288 ≤ offset)
    (h16 : q ≠ (if candidate then "candidate_vmul_8" else "vmul_8") ∨ 524288 ≤ offset)
    (h17 : q ≠ (if candidate then "candidate_vadd_1" else "vadd_1") ∨ 524288 ≤ offset)
    (h18 : q ≠ (if candidate then "candidate_vto_copy_3" else "vto_copy_3") ∨ 524288 ≤ offset)
    (h19 : q ≠ "out" ∨ 524288 ≤ offset)
    : t.s19.mem q offset = initial.mem q offset := by
  rw [stage19_frame_run M candidate t.s18 t.s19 t.h19 q offset h19,
    stage18_frame_run M candidate t.s17 t.s18 t.h18 q offset h18,
    stage17_frame_run M candidate t.s16 t.s17 t.h17 q offset h17,
    stage16_frame_run M candidate t.s15 t.s16 t.h16 q offset h16,
    stage15_frame_run M candidate t.s14 t.s15 t.h15 q offset h15,
    stage14_frame_run M candidate t.s13 t.s14 t.h14 q offset h14,
    stage13_frame_run M candidate t.s12 t.s13 t.h13 q offset h13,
    stage12_frame_run M candidate t.s11 t.s12 t.h12 q offset h12,
    stage11_frame_run M candidate t.s10 t.s11 t.h11 q offset h11,
    stage10_frame_run M candidate t.s9 t.s10 t.h10 q offset h10,
    stage9_frame_run M candidate t.s8 t.s9 t.h9 q offset h9,
    stage8_frame_run M candidate t.s7 t.s8 t.h8 q offset h8,
    stage7_frame_run M candidate t.s6 t.s7 t.h7 q offset h7,
    stage6_frame_run M candidate t.s5 t.s6 t.h6 q offset h6,
    stage5_frame_run M candidate t.s4 t.s5 t.h5 q offset h5,
    stage4_frame_run M candidate t.s3 t.s4 t.h4 q offset h4,
    stage3_frame_run M candidate t.s2 t.s3 t.h3 q offset h3,
    stage2_frame_run M candidate t.s1 t.s2 t.h2 q offset h2,
    stage1_frame_run M candidate t.s0 t.s1 t.h1 q offset h1,
    stage0_frame_run M candidate initial t.s0 t.h0 q offset h0]

theorem stage0_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds "input0")
    (hw : n ≤ bounds (if candidate then "candidate_vto_copy" else "vto_copy")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage0 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage0, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage1_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vto_copy" else "vto_copy"))
    (hw : n ≤ bounds (if candidate then "candidate_vpow_1" else "vpow_1")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage1 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage1, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage2_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vpow_1" else "vpow_1"))
    (hw : n ≤ bounds (if candidate then "candidate_vmean" else "vmean")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage2 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage2, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    try simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
      evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, Region.cast, Option.bind,
      Broadcast.leftIndex, Broadcast.rightIndex, integralMod, State.scatter_regs]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (intro i j
         refine Nat.lt_of_lt_of_le ?_ hr0
         have hi := i.isLt
         have hj := j.isLt
         omega)
      | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage3_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vmean" else "vmean"))
    (hw : n ≤ bounds (if candidate then "candidate_vadd" else "vadd")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage3 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage3, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage4_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vadd" else "vadd"))
    (hw : n ≤ bounds (if candidate then "candidate_vrsqrt" else "vrsqrt")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage4 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage4, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage5_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds "input1")
    (hw : n ≤ bounds (if candidate then "candidate_vto_copy_2" else "vto_copy_2")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage5 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage5, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage6_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vto_copy_2" else "vto_copy_2"))
    (hr1 : 128 ≤ bounds "parameter0")
    (hw : n ≤ bounds (if candidate then "candidate_vmul_2" else "vmul_2")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage6 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage6, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    try simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
      evalOp_unfold, State.setReg, Option.bind, numeric, numericLt, bop,
      Broadcast.leftIndex, Broadcast.rightIndex, integralMod, Region.cast]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage7_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vmul_2" else "vmul_2"))
    (hr1 : 524288 ≤ bounds (if candidate then "candidate_vto_copy" else "vto_copy"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_3" else "vmul_3")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage7 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage7, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage8_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vmul_2" else "vmul_2"))
    (hr1 : 4096 ≤ bounds (if candidate then "candidate_vrsqrt" else "vrsqrt"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_4" else "vmul_4")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage8 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage8, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage9_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vmul_3" else "vmul_3"))
    (hw : n ≤ bounds (if candidate then "candidate_vsum_1" else "vsum_1")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage9 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage9, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    try simp [Safety.safeAddress, Safety.safeMask, Safety.addressSafe, Safety.maskActive,
      evalOp_unfold, State.setReg, numeric, natLt, natLe, bop, Region.cast, Option.bind,
      Broadcast.leftIndex, Broadcast.rightIndex, integralMod, State.scatter_regs]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (intro i j
         refine Nat.lt_of_lt_of_le ?_ hr0
         have hi := i.isLt
         have hj := j.isLt
         omega)
      | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage10_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vrsqrt" else "vrsqrt"))
    (hw : n ≤ bounds (if candidate then "candidate_vpow_2" else "vpow_2")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage10 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage10, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage11_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vsum_1" else "vsum_1"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_5" else "vmul_5")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage11 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage11, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage12_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 4096)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vmul_5" else "vmul_5"))
    (hr1 : 4096 ≤ bounds (if candidate then "candidate_vpow_2" else "vpow_2"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_6" else "vmul_6")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage12 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage12, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage13_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 4096 ≤ bounds (if candidate then "candidate_vmul_6" else "vmul_6"))
    (hw : n ≤ bounds (if candidate then "candidate_vdiv" else "vdiv")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage13 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage13, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage14_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vto_copy" else "vto_copy"))
    (hw : n ≤ bounds (if candidate then "candidate_vpow_3" else "vpow_3")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage14 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage14, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage15_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vpow_3" else "vpow_3"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_7" else "vmul_7")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage15 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage15, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage16_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vdiv" else "vdiv"))
    (hr1 : 524288 ≤ bounds (if candidate then "candidate_vmul_7" else "vmul_7"))
    (hw : n ≤ bounds (if candidate then "candidate_vmul_8" else "vmul_8")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage16 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage16, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage17_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vmul_4" else "vmul_4"))
    (hr1 : 524288 ≤ bounds (if candidate then "candidate_vmul_8" else "vmul_8"))
    (hw : n ≤ bounds (if candidate then "candidate_vadd_1" else "vadd_1")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage17 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage17, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | (refine Nat.lt_of_lt_of_le ?_ hr1; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage18_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vadd_1" else "vadd_1"))
    (hw : n ≤ bounds (if candidate then "candidate_vto_copy_3" else "vto_copy_3")) (s : State α) :
    Safety.traceSafeList (model M) bounds (stage18 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage18, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem stage19_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool) (n : Nat) (bounded : n ≤ 524288)
    (bounds : RegionName → Nat)
    (hr0 : 524288 ≤ bounds (if candidate then "candidate_vto_copy_3" else "vto_copy_3"))
    (hw : n ≤ bounds "out") (s : State α) :
    Safety.traceSafeList (model M) bounds (stage19 candidate n).surfaceBody s := by
  cases candidate
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    simp [stage19, ComputeKernel.surfaceBody, Safety.traceSafeList, Safety.stepSafe,
      Safety.safeExpr, Safety.safeCompute, Safety.safeOp, Safety.safeAddress, Safety.safeMask,
      Safety.addressSafe, Safety.maskActive, step, evalExpr, evalComputeOp, evalOp_unfold,
      State.setReg, numeric, natLt, natLe, bop, store, Region.cast, ComputeDType.eraseDType,
      Broadcast.leftIndex, Broadcast.rightIndex, Option.bind, State.scatter_regs, integralMod]
    try simp only [Safety.safeOp.eq_def]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro i; first
      | (refine Nat.lt_of_lt_of_le ?_ hr0; first | (have hi := i.isLt; omega) | (have hi := i.1.isLt; have hj := i.2.1.isLt; omega))
      | exact Nat.lt_of_lt_of_le i.isLt hw)

theorem trace_safe {α : Type} [Inhabited α] (M : Algebra α) (candidate : Bool)
    (bounds : RegionName → Nat)
    (hx0 : 128 ≤ bounds "parameter0")
    (hx1 : 524288 ≤ bounds "input0")
    (hx2 : 524288 ≤ bounds "input1")
    (h0 : 524288 ≤ bounds (if candidate then "candidate_vto_copy" else "vto_copy"))
    (h1 : 524288 ≤ bounds (if candidate then "candidate_vpow_1" else "vpow_1"))
    (h2 : 4096 ≤ bounds (if candidate then "candidate_vmean" else "vmean"))
    (h3 : 4096 ≤ bounds (if candidate then "candidate_vadd" else "vadd"))
    (h4 : 4096 ≤ bounds (if candidate then "candidate_vrsqrt" else "vrsqrt"))
    (h5 : 524288 ≤ bounds (if candidate then "candidate_vto_copy_2" else "vto_copy_2"))
    (h6 : 524288 ≤ bounds (if candidate then "candidate_vmul_2" else "vmul_2"))
    (h7 : 524288 ≤ bounds (if candidate then "candidate_vmul_3" else "vmul_3"))
    (h8 : 524288 ≤ bounds (if candidate then "candidate_vmul_4" else "vmul_4"))
    (h9 : 4096 ≤ bounds (if candidate then "candidate_vsum_1" else "vsum_1"))
    (h10 : 4096 ≤ bounds (if candidate then "candidate_vpow_2" else "vpow_2"))
    (h11 : 4096 ≤ bounds (if candidate then "candidate_vmul_5" else "vmul_5"))
    (h12 : 4096 ≤ bounds (if candidate then "candidate_vmul_6" else "vmul_6"))
    (h13 : 524288 ≤ bounds (if candidate then "candidate_vdiv" else "vdiv"))
    (h14 : 524288 ≤ bounds (if candidate then "candidate_vpow_3" else "vpow_3"))
    (h15 : 524288 ≤ bounds (if candidate then "candidate_vmul_7" else "vmul_7"))
    (h16 : 524288 ≤ bounds (if candidate then "candidate_vmul_8" else "vmul_8"))
    (h17 : 524288 ≤ bounds (if candidate then "candidate_vadd_1" else "vadd_1"))
    (h18 : 524288 ≤ bounds (if candidate then "candidate_vto_copy_3" else "vto_copy_3"))
    (h19 : 524288 ≤ bounds "out")
    (initial : State α) (chain : Trace M candidate initial) :
    Safety.traceSafeList (model M) bounds (source candidate).surfaceBody initial := by
  rw [source_stages]
  rw [Safety.traceSafeList_append]
  refine ⟨stage0_safe M candidate 524288 (by decide) bounds hx1 h0 initial, ?_⟩
  intro t0 hrun0
  have e0 : t0 = chain.s0 := Option.some.inj (hrun0.symm.trans chain.h0)
  subst t0
  rw [Safety.traceSafeList_append]
  refine ⟨stage1_safe M candidate 524288 (by decide) bounds h0 h1 chain.s0, ?_⟩
  intro t1 hrun1
  have e1 : t1 = chain.s1 := Option.some.inj (hrun1.symm.trans chain.h1)
  subst t1
  rw [Safety.traceSafeList_append]
  refine ⟨stage2_safe M candidate 4096 (by decide) bounds h1 h2 chain.s1, ?_⟩
  intro t2 hrun2
  have e2 : t2 = chain.s2 := Option.some.inj (hrun2.symm.trans chain.h2)
  subst t2
  rw [Safety.traceSafeList_append]
  refine ⟨stage3_safe M candidate 4096 (by decide) bounds h2 h3 chain.s2, ?_⟩
  intro t3 hrun3
  have e3 : t3 = chain.s3 := Option.some.inj (hrun3.symm.trans chain.h3)
  subst t3
  rw [Safety.traceSafeList_append]
  refine ⟨stage4_safe M candidate 4096 (by decide) bounds h3 h4 chain.s3, ?_⟩
  intro t4 hrun4
  have e4 : t4 = chain.s4 := Option.some.inj (hrun4.symm.trans chain.h4)
  subst t4
  rw [Safety.traceSafeList_append]
  refine ⟨stage5_safe M candidate 524288 (by decide) bounds hx2 h5 chain.s4, ?_⟩
  intro t5 hrun5
  have e5 : t5 = chain.s5 := Option.some.inj (hrun5.symm.trans chain.h5)
  subst t5
  rw [Safety.traceSafeList_append]
  refine ⟨stage6_safe M candidate 524288 (by decide) bounds h5 hx0 h6 chain.s5, ?_⟩
  intro t6 hrun6
  have e6 : t6 = chain.s6 := Option.some.inj (hrun6.symm.trans chain.h6)
  subst t6
  rw [Safety.traceSafeList_append]
  refine ⟨stage7_safe M candidate 524288 (by decide) bounds h6 h0 h7 chain.s6, ?_⟩
  intro t7 hrun7
  have e7 : t7 = chain.s7 := Option.some.inj (hrun7.symm.trans chain.h7)
  subst t7
  rw [Safety.traceSafeList_append]
  refine ⟨stage8_safe M candidate 524288 (by decide) bounds h6 h4 h8 chain.s7, ?_⟩
  intro t8 hrun8
  have e8 : t8 = chain.s8 := Option.some.inj (hrun8.symm.trans chain.h8)
  subst t8
  rw [Safety.traceSafeList_append]
  refine ⟨stage9_safe M candidate 4096 (by decide) bounds h7 h9 chain.s8, ?_⟩
  intro t9 hrun9
  have e9 : t9 = chain.s9 := Option.some.inj (hrun9.symm.trans chain.h9)
  subst t9
  rw [Safety.traceSafeList_append]
  refine ⟨stage10_safe M candidate 4096 (by decide) bounds h4 h10 chain.s9, ?_⟩
  intro t10 hrun10
  have e10 : t10 = chain.s10 := Option.some.inj (hrun10.symm.trans chain.h10)
  subst t10
  rw [Safety.traceSafeList_append]
  refine ⟨stage11_safe M candidate 4096 (by decide) bounds h9 h11 chain.s10, ?_⟩
  intro t11 hrun11
  have e11 : t11 = chain.s11 := Option.some.inj (hrun11.symm.trans chain.h11)
  subst t11
  rw [Safety.traceSafeList_append]
  refine ⟨stage12_safe M candidate 4096 (by decide) bounds h11 h10 h12 chain.s11, ?_⟩
  intro t12 hrun12
  have e12 : t12 = chain.s12 := Option.some.inj (hrun12.symm.trans chain.h12)
  subst t12
  rw [Safety.traceSafeList_append]
  refine ⟨stage13_safe M candidate 524288 (by decide) bounds h12 h13 chain.s12, ?_⟩
  intro t13 hrun13
  have e13 : t13 = chain.s13 := Option.some.inj (hrun13.symm.trans chain.h13)
  subst t13
  rw [Safety.traceSafeList_append]
  refine ⟨stage14_safe M candidate 524288 (by decide) bounds h0 h14 chain.s13, ?_⟩
  intro t14 hrun14
  have e14 : t14 = chain.s14 := Option.some.inj (hrun14.symm.trans chain.h14)
  subst t14
  rw [Safety.traceSafeList_append]
  refine ⟨stage15_safe M candidate 524288 (by decide) bounds h14 h15 chain.s14, ?_⟩
  intro t15 hrun15
  have e15 : t15 = chain.s15 := Option.some.inj (hrun15.symm.trans chain.h15)
  subst t15
  rw [Safety.traceSafeList_append]
  refine ⟨stage16_safe M candidate 524288 (by decide) bounds h13 h15 h16 chain.s15, ?_⟩
  intro t16 hrun16
  have e16 : t16 = chain.s16 := Option.some.inj (hrun16.symm.trans chain.h16)
  subst t16
  rw [Safety.traceSafeList_append]
  refine ⟨stage17_safe M candidate 524288 (by decide) bounds h8 h16 h17 chain.s16, ?_⟩
  intro t17 hrun17
  have e17 : t17 = chain.s17 := Option.some.inj (hrun17.symm.trans chain.h17)
  subst t17
  rw [Safety.traceSafeList_append]
  refine ⟨stage18_safe M candidate 524288 (by decide) bounds h17 h18 chain.s17, ?_⟩
  intro t18 hrun18
  have e18 : t18 = chain.s18 := Option.some.inj (hrun18.symm.trans chain.h18)
  subst t18
  exact stage19_safe M candidate 524288 (by decide) bounds h18 h19 chain.s18

def io (α : Type) : ProgramIO α α where
  inputs := [⟨.bf16,[128],"parameter0"⟩, ⟨.bf16,[524288],"input0"⟩, ⟨.bf16,[524288],"input1"⟩]
  outputs := [⟨.bf16,[524288],"out"⟩]
  scratch := [⟨.real,[524288],"vto_copy"⟩,
    ⟨.real,[524288],"vpow_1"⟩,
    ⟨.real,[4096],"vmean"⟩,
    ⟨.real,[4096],"vadd"⟩,
    ⟨.real,[4096],"vrsqrt"⟩,
    ⟨.real,[524288],"vto_copy_2"⟩,
    ⟨.real,[524288],"vmul_2"⟩,
    ⟨.real,[524288],"vmul_3"⟩,
    ⟨.real,[524288],"vmul_4"⟩,
    ⟨.real,[4096],"vsum_1"⟩,
    ⟨.real,[4096],"vpow_2"⟩,
    ⟨.real,[4096],"vmul_5"⟩,
    ⟨.real,[4096],"vmul_6"⟩,
    ⟨.real,[524288],"vdiv"⟩,
    ⟨.real,[524288],"vpow_3"⟩,
    ⟨.real,[524288],"vmul_7"⟩,
    ⟨.real,[524288],"vmul_8"⟩,
    ⟨.real,[524288],"vadd_1"⟩,
    ⟨.bf16,[524288],"vto_copy_3"⟩,
    ⟨.real,[524288],"candidate_vto_copy"⟩,
    ⟨.real,[524288],"candidate_vpow_1"⟩,
    ⟨.real,[4096],"candidate_vmean"⟩,
    ⟨.real,[4096],"candidate_vadd"⟩,
    ⟨.real,[4096],"candidate_vrsqrt"⟩,
    ⟨.real,[524288],"candidate_vto_copy_2"⟩,
    ⟨.real,[524288],"candidate_vmul_2"⟩,
    ⟨.real,[524288],"candidate_vmul_3"⟩,
    ⟨.real,[524288],"candidate_vmul_4"⟩,
    ⟨.real,[4096],"candidate_vsum_1"⟩,
    ⟨.real,[4096],"candidate_vpow_2"⟩,
    ⟨.real,[4096],"candidate_vmul_5"⟩,
    ⟨.real,[4096],"candidate_vmul_6"⟩,
    ⟨.real,[524288],"candidate_vdiv"⟩,
    ⟨.real,[524288],"candidate_vpow_3"⟩,
    ⟨.real,[524288],"candidate_vmul_7"⟩,
    ⟨.real,[524288],"candidate_vmul_8"⟩,
    ⟨.real,[524288],"candidate_vadd_1"⟩,
    ⟨.bf16,[524288],"candidate_vto_copy_3"⟩]
  buffers := ["parameter0", "input0", "input1", "out", "vto_copy", "vpow_1", "vmean", "vadd", "vrsqrt", "vto_copy_2", "vmul_2", "vmul_3", "vmul_4", "vsum_1", "vpow_2", "vmul_5", "vmul_6", "vdiv", "vpow_3", "vmul_7", "vmul_8", "vadd_1", "vto_copy_3", "candidate_vto_copy", "candidate_vpow_1", "candidate_vmean", "candidate_vadd", "candidate_vrsqrt", "candidate_vto_copy_2", "candidate_vmul_2", "candidate_vmul_3", "candidate_vmul_4", "candidate_vsum_1", "candidate_vpow_2", "candidate_vmul_5", "candidate_vmul_6", "candidate_vdiv", "candidate_vpow_3", "candidate_vmul_7", "candidate_vmul_8", "candidate_vadd_1", "candidate_vto_copy_3"]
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
  jobs := [{kernel := source candidate, backend := model M, pids := fun _ => 0}]
  outputPrecision := [.bf16]

open scoped VeriTile.Spec
/-- Complete safe successful typed IO equivalence of the actual source graph. -/
theorem equivalent {α : Type} [Inhabited α] (M : Algebra α)
    (allowed : (io α).Inputs → Prop) (domain : FP.Guarded.Domain α)
    (R : Spec.Assumptions FP.GuardedFragment) :
    pipeline M Bool.false allowed domain ≡[R] pipeline M Bool.true allowed domain := by
  apply ProgramIO.GuardedProgram.of_equivalent
  · rfl
  intro vals _ bounds boundedIO initial _
  change (io α).InBounds bounds vals at boundedIO
  have hx0 : 128 ≤ bounds "parameter0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [128] (i,PUnit.unit) < bounds "parameter0" := boundedIO.2.1 (0 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hx1 : 524288 ≤ bounds "input0" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input0" := boundedIO.2.1 (1 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hx2 : 524288 ≤ bounds "input1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "input1" := boundedIO.2.1 (2 : Fin 3) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have hy : 524288 ≤ bounds "out" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "out" := boundedIO.2.2.1 (0 : Fin 1) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h0 : 524288 ≤ bounds "vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy" := boundedIO.2.2.2 (0 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h1 : 524288 ≤ bounds "vpow_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vpow_1" := boundedIO.2.2.2 (1 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h2 : 4096 ≤ bounds "vmean" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vmean" := boundedIO.2.2.2 (2 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h3 : 4096 ≤ bounds "vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vadd" := boundedIO.2.2.2 (3 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h4 : 4096 ≤ bounds "vrsqrt" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vrsqrt" := boundedIO.2.2.2 (4 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h5 : 524288 ≤ bounds "vto_copy_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_2" := boundedIO.2.2.2 (5 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h6 : 524288 ≤ bounds "vmul_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_2" := boundedIO.2.2.2 (6 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h7 : 524288 ≤ bounds "vmul_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_3" := boundedIO.2.2.2 (7 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h8 : 524288 ≤ bounds "vmul_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_4" := boundedIO.2.2.2 (8 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h9 : 4096 ≤ bounds "vsum_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vsum_1" := boundedIO.2.2.2 (9 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h10 : 4096 ≤ bounds "vpow_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vpow_2" := boundedIO.2.2.2 (10 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h11 : 4096 ≤ bounds "vmul_5" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vmul_5" := boundedIO.2.2.2 (11 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h12 : 4096 ≤ bounds "vmul_6" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "vmul_6" := boundedIO.2.2.2 (12 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h13 : 524288 ≤ bounds "vdiv" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vdiv" := boundedIO.2.2.2 (13 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h14 : 524288 ≤ bounds "vpow_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vpow_3" := boundedIO.2.2.2 (14 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h15 : 524288 ≤ bounds "vmul_7" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_7" := boundedIO.2.2.2 (15 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h16 : 524288 ≤ bounds "vmul_8" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vmul_8" := boundedIO.2.2.2 (16 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h17 : 524288 ≤ bounds "vadd_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vadd_1" := boundedIO.2.2.2 (17 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h18 : 524288 ≤ bounds "vto_copy_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "vto_copy_3" := boundedIO.2.2.2 (18 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h19 : 524288 ≤ bounds "candidate_vto_copy" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy" := boundedIO.2.2.2 (19 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h20 : 524288 ≤ bounds "candidate_vpow_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vpow_1" := boundedIO.2.2.2 (20 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h21 : 4096 ≤ bounds "candidate_vmean" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vmean" := boundedIO.2.2.2 (21 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h22 : 4096 ≤ bounds "candidate_vadd" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vadd" := boundedIO.2.2.2 (22 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h23 : 4096 ≤ bounds "candidate_vrsqrt" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vrsqrt" := boundedIO.2.2.2 (23 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h24 : 524288 ≤ bounds "candidate_vto_copy_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_2" := boundedIO.2.2.2 (24 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h25 : 524288 ≤ bounds "candidate_vmul_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_2" := boundedIO.2.2.2 (25 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h26 : 524288 ≤ bounds "candidate_vmul_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_3" := boundedIO.2.2.2 (26 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h27 : 524288 ≤ bounds "candidate_vmul_4" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_4" := boundedIO.2.2.2 (27 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h28 : 4096 ≤ bounds "candidate_vsum_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vsum_1" := boundedIO.2.2.2 (28 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h29 : 4096 ≤ bounds "candidate_vpow_2" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vpow_2" := boundedIO.2.2.2 (29 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h30 : 4096 ≤ bounds "candidate_vmul_5" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vmul_5" := boundedIO.2.2.2 (30 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h31 : 4096 ≤ bounds "candidate_vmul_6" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [4096] (i,PUnit.unit) < bounds "candidate_vmul_6" := boundedIO.2.2.2 (31 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h32 : 524288 ≤ bounds "candidate_vdiv" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vdiv" := boundedIO.2.2.2 (32 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h33 : 524288 ≤ bounds "candidate_vpow_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vpow_3" := boundedIO.2.2.2 (33 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h34 : 524288 ≤ bounds "candidate_vmul_7" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_7" := boundedIO.2.2.2 (34 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h35 : 524288 ≤ bounds "candidate_vmul_8" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vmul_8" := boundedIO.2.2.2 (35 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h36 : 524288 ≤ bounds "candidate_vadd_1" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vadd_1" := boundedIO.2.2.2 (36 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  have h37 : 524288 ≤ bounds "candidate_vto_copy_3" := bound_of_lanes fun i => by
    have h : TileShape.linearIndex [524288] (i,PUnit.unit) < bounds "candidate_vto_copy_3" := boundedIO.2.2.2 (37 : Fin 38) (i,PUnit.unit) trivial
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
  let job : Invocation α := {kernel := source Bool.false, backend := model M, pids := fun _ => 0}
  let seed := job.initial initial
  obtain ⟨left⟩ : Nonempty (Trace M Bool.false seed) := ⟨trace M Bool.false seed⟩
  obtain ⟨right⟩ : Nonempty (Trace M Bool.true seed) := ⟨trace M Bool.true seed⟩
  refine ⟨?_, ?_, left.s19, right.s19, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact trace_safe M Bool.false bounds hx0 hx1 hx2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hy seed left
  · simp [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, scheduleSafe_singleton, Invocation.Safe, TraceSafe]
    exact trace_safe M Bool.true bounds hx0 hx1 hx2 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 hy seed right
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, runSchedule_singleton, Invocation.run, FP.Structural.exec] using
      trace_run M Bool.false seed left
  · simpa [pipeline, ProgramIO.GuardedProgram.implementation, ProgramIO.Implementation.toProgramIO,
      ProgramIO.Implementation.toVariant, ProgramIO.Implementation.relativeVariant, ProgramIO.Variant.toProgramIO, runSchedule_singleton, Invocation.run, FP.Structural.exec] using
      trace_run M Bool.true seed right
  · intro o j _
    have ho : o = (0 : Fin 1) := Fin.eq_zero o
    subst o
    change mapCell id (left.s19.mem "out" (TileShape.linearIndex [524288] j)) =
      mapCell id (right.s19.mem "out" (TileShape.linearIndex [524288] j))
    simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using
      congrArg (mapCell id) (trace_same_output M seed left right j.1)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have oy := outside_of_lanes (n := 524288) q "out" offset fun i => by
      have h : q ≠ "out" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o0 := outside_of_lanes (n := 524288) q "vto_copy" offset fun i => by
      have h : q ≠ "vto_copy" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (0 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o1 := outside_of_lanes (n := 524288) q "vpow_1" offset fun i => by
      have h : q ≠ "vpow_1" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (1 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o2 := outside_of_lanes (n := 4096) q "vmean" offset fun i => by
      have h : q ≠ "vmean" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (2 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o3 := outside_of_lanes (n := 4096) q "vadd" offset fun i => by
      have h : q ≠ "vadd" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (3 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o4 := outside_of_lanes (n := 4096) q "vrsqrt" offset fun i => by
      have h : q ≠ "vrsqrt" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (4 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o5 := outside_of_lanes (n := 524288) q "vto_copy_2" offset fun i => by
      have h : q ≠ "vto_copy_2" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (5 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o6 := outside_of_lanes (n := 524288) q "vmul_2" offset fun i => by
      have h : q ≠ "vmul_2" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (6 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o7 := outside_of_lanes (n := 524288) q "vmul_3" offset fun i => by
      have h : q ≠ "vmul_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (7 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o8 := outside_of_lanes (n := 524288) q "vmul_4" offset fun i => by
      have h : q ≠ "vmul_4" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (8 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o9 := outside_of_lanes (n := 4096) q "vsum_1" offset fun i => by
      have h : q ≠ "vsum_1" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (9 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o10 := outside_of_lanes (n := 4096) q "vpow_2" offset fun i => by
      have h : q ≠ "vpow_2" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (10 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o11 := outside_of_lanes (n := 4096) q "vmul_5" offset fun i => by
      have h : q ≠ "vmul_5" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (11 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o12 := outside_of_lanes (n := 4096) q "vmul_6" offset fun i => by
      have h : q ≠ "vmul_6" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (12 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o13 := outside_of_lanes (n := 524288) q "vdiv" offset fun i => by
      have h : q ≠ "vdiv" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (13 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o14 := outside_of_lanes (n := 524288) q "vpow_3" offset fun i => by
      have h : q ≠ "vpow_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (14 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o15 := outside_of_lanes (n := 524288) q "vmul_7" offset fun i => by
      have h : q ≠ "vmul_7" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (15 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o16 := outside_of_lanes (n := 524288) q "vmul_8" offset fun i => by
      have h : q ≠ "vmul_8" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (16 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o17 := outside_of_lanes (n := 524288) q "vadd_1" offset fun i => by
      have h : q ≠ "vadd_1" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (17 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o18 := outside_of_lanes (n := 524288) q "vto_copy_3" offset fun i => by
      have h : q ≠ "vto_copy_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (18 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    exact (trace_frame M Bool.false seed left q offset o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 oy).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)
  · intro q offset outside
    change (io α).Outside vals q offset at outside
    have oy := outside_of_lanes (n := 524288) q "out" offset fun i => by
      have h : q ≠ "out" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.1 (0 : Fin 1) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o19 := outside_of_lanes (n := 524288) q "candidate_vto_copy" offset fun i => by
      have h : q ≠ "candidate_vto_copy" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (19 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o20 := outside_of_lanes (n := 524288) q "candidate_vpow_1" offset fun i => by
      have h : q ≠ "candidate_vpow_1" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (20 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o21 := outside_of_lanes (n := 4096) q "candidate_vmean" offset fun i => by
      have h : q ≠ "candidate_vmean" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (21 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o22 := outside_of_lanes (n := 4096) q "candidate_vadd" offset fun i => by
      have h : q ≠ "candidate_vadd" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (22 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o23 := outside_of_lanes (n := 4096) q "candidate_vrsqrt" offset fun i => by
      have h : q ≠ "candidate_vrsqrt" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (23 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o24 := outside_of_lanes (n := 524288) q "candidate_vto_copy_2" offset fun i => by
      have h : q ≠ "candidate_vto_copy_2" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (24 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o25 := outside_of_lanes (n := 524288) q "candidate_vmul_2" offset fun i => by
      have h : q ≠ "candidate_vmul_2" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (25 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o26 := outside_of_lanes (n := 524288) q "candidate_vmul_3" offset fun i => by
      have h : q ≠ "candidate_vmul_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (26 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o27 := outside_of_lanes (n := 524288) q "candidate_vmul_4" offset fun i => by
      have h : q ≠ "candidate_vmul_4" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (27 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o28 := outside_of_lanes (n := 4096) q "candidate_vsum_1" offset fun i => by
      have h : q ≠ "candidate_vsum_1" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (28 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o29 := outside_of_lanes (n := 4096) q "candidate_vpow_2" offset fun i => by
      have h : q ≠ "candidate_vpow_2" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (29 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o30 := outside_of_lanes (n := 4096) q "candidate_vmul_5" offset fun i => by
      have h : q ≠ "candidate_vmul_5" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (30 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o31 := outside_of_lanes (n := 4096) q "candidate_vmul_6" offset fun i => by
      have h : q ≠ "candidate_vmul_6" ∨ offset ≠ TileShape.linearIndex [4096] (i,PUnit.unit) := outside.2 (31 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o32 := outside_of_lanes (n := 524288) q "candidate_vdiv" offset fun i => by
      have h : q ≠ "candidate_vdiv" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (32 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o33 := outside_of_lanes (n := 524288) q "candidate_vpow_3" offset fun i => by
      have h : q ≠ "candidate_vpow_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (33 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o34 := outside_of_lanes (n := 524288) q "candidate_vmul_7" offset fun i => by
      have h : q ≠ "candidate_vmul_7" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (34 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o35 := outside_of_lanes (n := 524288) q "candidate_vmul_8" offset fun i => by
      have h : q ≠ "candidate_vmul_8" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (35 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o36 := outside_of_lanes (n := 524288) q "candidate_vadd_1" offset fun i => by
      have h : q ≠ "candidate_vadd_1" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (36 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    have o37 := outside_of_lanes (n := 524288) q "candidate_vto_copy_3" offset fun i => by
      have h : q ≠ "candidate_vto_copy_3" ∨ offset ≠ TileShape.linearIndex [524288] (i,PUnit.unit) := outside.2 (37 : Fin 38) (i,PUnit.unit) trivial
      simpa only [TileShape.linearIndex, TileShape.product, Nat.mul_one, Nat.add_zero] using h
    exact (trace_frame M Bool.true seed right q offset o19 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36 o37 oy).trans
      (congrFun (congrFun (Invocation.initial_mem job initial) q) offset)

#axiomsClean source_stages
#axiomsClean trace_same_output
#axiomsClean trace_safe
#axiomsClean trace_frame
#axiomsClean equivalent
#print_fp_assumptions equivalent

theorem original_instance : VeriTile.Bench.PretrainKernels.local_qknorm_dx.Kernels.original = source Bool.false := by rfl

theorem candidate_instance : VeriTile.Bench.PretrainKernels.local_qknorm_dx.Kernels.candidate = source Bool.true := by rfl

theorem public_io (α : Type) : VeriTile.Bench.PretrainKernels.local_qknorm_dx.IO.FP.io α = io α := by rfl

#axiomsClean original_instance
#axiomsClean candidate_instance
#axiomsClean public_io

end
end VeriTile.Bench.PretrainKernels.local_qknorm_dx.SourceGraph
